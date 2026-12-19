/-
  Recovery.lean -- durability / crash-recovery model for a flash-sale style
  course-selection service.

  MODEL.  Every seat grant is appended to a durable write-ahead log (WAL) as an
  `Event` carrying the request id, the student and the section.  Seats are never
  materialised by mutating a shared counter on the hot path: the authoritative
  seat count of a section is a *fold* of the log.  Recovery after a crash is
  therefore just `replay`.  A crash may truncate the log at an arbitrary prefix
  (the tail that was written but not fsynced is lost), which is modelled by
  `List.take`.

  Proved here (core Lean 4, no Mathlib, no axioms, no `sorry`):

    * replay_inv           -- replay never oversells a section
    * replay_prefix_safe   -- a crash at ANY prefix leaves a safe state
    * replay_append        -- replay is a monoid homomorphism (checkpoint soundness)
    * replay_mono          -- replay never decreases a seat count
    * replay_take_le       -- seat counts are monotone in the log prefix
    * replay_prefix_bracket-- every recovered prefix is bracketed by s0 and the full log
    * crash_bounded_loss   -- fsynced prefix => never more grants than acks
    * crash_loss_bound     -- the number of grants lost is bounded by the lost suffix length
    * double_crash_safe    -- recovery is itself crash-safe
    * dedup_sublist        -- dedup only ever drops events

  Two honest NEGATIVE results are machine-checked rather than papered over:

    * dedup_not_replay_preserving -- `replay (dedup log) = replay log` is FALSE
      for the specified `apply`: a retry of a request that was *granted* while
      seats remained is charged a second seat.  So request-id idempotency cannot
      be recovered by post-hoc log filtering.
    * replay_not_stable -- replaying the same log twice from the state it reaches
      is not a fixed point (again: seats keep being granted).

  Because of the first, the file also models the actual fix: a stateful grant
  decision that consults a set of already-granted request ids (`DState`,
  `applyD`, `replayD`), for which retries genuinely are no-ops and
  `replayD_dedup_eq` holds.
-/

set_option linter.deprecated false

namespace Recovery

/-! ## 1. Data model -/

/-- A grant event as it appears in the write-ahead log. -/
structure Event where
  reqId : Nat
  stu : Nat
  sec : Nat
deriving DecidableEq, Repr

/-- Seat state of one section. `cap` is the seat capacity, `taken` the number of
seats already granted. -/
structure SecState where
  cap : Nat
  taken : Nat
deriving DecidableEq, Repr

/-- The safety invariant: a section never grants more seats than it has. -/
def Inv (s : SecState) : Prop := s.taken ≤ s.cap

/-- One step of the fold: grant a seat iff the event targets this section and a
seat is still free.  This is the *only* place seats are created, so it is the
only place `Inv` can be broken -- and it explicitly guards on `taken < cap`. -/
def apply (target : Nat) (s : SecState) (e : Event) : SecState :=
  if e.sec = target ∧ s.taken < s.cap then ⟨s.cap, s.taken + 1⟩ else s

/-- Replay a log from a starting state.  A left fold: exactly what a recovering
server does, and exactly what the hot path does over an append-only buffer. -/
def replay (target : Nat) (log : List Event) (s0 : SecState) : SecState :=
  log.foldl (apply target) s0

/-! ## 2. Step lemmas -/

theorem apply_cap (target : Nat) (s : SecState) (e : Event) :
    (apply target s e).cap = s.cap := by
  unfold apply
  split <;> rfl

theorem apply_taken_le (target : Nat) (s : SecState) (e : Event) :
    s.taken ≤ (apply target s e).taken := by
  unfold apply
  split
  · exact Nat.le_succ s.taken
  · exact Nat.le_refl s.taken

theorem apply_taken_le_succ (target : Nat) (s : SecState) (e : Event) :
    (apply target s e).taken ≤ s.taken + 1 := by
  unfold apply
  split
  · exact Nat.le_refl _
  · omega

theorem apply_inv (target : Nat) (s : SecState) (e : Event) (h : Inv s) :
    Inv (apply target s e) := by
  unfold Inv at *
  unfold apply
  split
  · rename_i hg
    show s.taken + 1 ≤ s.cap
    omega
  · exact h

theorem secState_ext {s t : SecState} (h1 : s.cap = t.cap) (h2 : s.taken = t.taken) :
    s = t := by
  cases s; cases t; simp_all

/-! ## 3. Replay preserves the safety invariant -/

theorem foldl_apply_inv (target : Nat) (log : List Event) (s : SecState)
    (h : Inv s) : Inv (log.foldl (apply target) s) := by
  induction log generalizing s with
  | nil => exact h
  | cons e es ih => exact ih (apply target s e) (apply_inv target s e h)

/-- **Theorem 1.** Replay never oversells, from any safe starting state. -/
theorem replay_inv (target : Nat) (log : List Event) (s0 : SecState)
    (h : Inv s0) : Inv (replay target log s0) :=
  foldl_apply_inv target log s0 h

/-- **Theorem 2 (crash safety).** A crash may truncate the log at *any* prefix;
the state rebuilt from that prefix is still safe.  No overselling after recovery,
whatever the machine did. -/
theorem replay_prefix_safe (target : Nat) (log : List Event) (s0 : SecState)
    (n : Nat) (h : Inv s0) : Inv (replay target (log.take n) s0) :=
  replay_inv target (log.take n) s0 h

/-- Recovery from the empty log is the identity: a total loss of the log is
survivable, it just forgets grants. -/
theorem replay_nil (target : Nat) (s0 : SecState) : replay target [] s0 = s0 := rfl

/-! ## 4. Replay is a homomorphism -/

/-- **Theorem 3 (checkpoint soundness).** Replaying `l1 ++ l2` equals replaying
`l1` then replaying `l2` on the result.  This is what makes snapshot +
incremental replay equal to a full replay, i.e. what makes checkpointing sound. -/
theorem replay_append (target : Nat) (l1 l2 : List Event) (s0 : SecState) :
    replay target (l1 ++ l2) s0 = replay target l2 (replay target l1 s0) :=
  List.foldl_append ..

/-! ## 5. Monotonicity -/

theorem foldl_apply_mono (target : Nat) (log : List Event) (s : SecState) :
    s.taken ≤ (log.foldl (apply target) s).taken := by
  induction log generalizing s with
  | nil => exact Nat.le_refl s.taken
  | cons e es ih => exact Nat.le_trans (apply_taken_le target s e) (ih (apply target s e))

/-- **Theorem 4.** Replay never decreases the number of granted seats. -/
theorem replay_mono (target : Nat) (log : List Event) (s0 : SecState) :
    s0.taken ≤ (replay target log s0).taken :=
  foldl_apply_mono target log s0

theorem foldl_apply_cap (target : Nat) (log : List Event) (s : SecState) :
    (log.foldl (apply target) s).cap = s.cap := by
  induction log generalizing s with
  | nil => rfl
  | cons e es ih => rw [List.foldl_cons, ih, apply_cap]

/-- Replay at most one seat per event: the quantitative loss bound. -/
theorem foldl_apply_taken_le (target : Nat) (log : List Event) (s : SecState) :
    (log.foldl (apply target) s).taken ≤ s.taken + log.length := by
  induction log generalizing s with
  | nil => simp
  | cons e es ih =>
      rw [List.foldl_cons, List.length_cons]
      have := ih (apply target s e)
      have h1 := apply_taken_le_succ target s e
      omega

/-- **Prefix monotonicity.** A longer log prefix grants at least as many seats,
because the whole log is the prefix followed by its dropped suffix. -/
theorem replay_take_le (target : Nat) (log : List Event) (s0 : SecState) (n : Nat) :
    (replay target (log.take n) s0).taken ≤ (replay target log s0).taken := by
  have h : replay target log s0 = replay target (log.drop n) (replay target (log.take n) s0) := by
    rw [← replay_append, List.take_append_drop]
  rw [h]
  exact replay_mono target (log.drop n) (replay target (log.take n) s0)

/-- **Prefix safety, quantitative form.** Whatever prefix the crash left, the
recovered state is safe and its grant count is bracketed by the pre-crash state
and the full log.  A crash can only ever *lose* grants. -/
theorem replay_prefix_bracket (target : Nat) (log : List Event) (s0 : SecState)
    (n : Nat) (h : Inv s0) :
    Inv (replay target (log.take n) s0)
      ∧ s0.taken ≤ (replay target (log.take n) s0).taken
      ∧ (replay target (log.take n) s0).taken ≤ (replay target log s0).taken :=
  ⟨replay_prefix_safe target log s0 n h,
   replay_mono target (log.take n) s0,
   replay_take_le target log s0 n⟩

/-- **Crash at a checkpoint boundary.** Splitting the log at a checkpoint `l1`
and crashing `n` events into the tail replays exactly as: checkpoint, then the
surviving tail. -/
theorem replay_crash_at_checkpoint (target : Nat) (l1 l2 : List Event)
    (s0 : SecState) (n : Nat) :
    replay target ((l1 ++ l2).take (l1.length + n)) s0
      = replay target (l2.take n) (replay target l1 s0) := by
  have h1 : List.take (l1.length + n) (l1 ++ l2) = l1 ++ List.take n l2 := by
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  rw [h1, replay_append]

/-! ## 6. Request-id deduplication: structure -/

/-- Keep the first occurrence of every request id, structurally. -/
def dedup.go (seen : List Nat) : List Event → List Event
  | [] => []
  | e :: es =>
      if e.reqId ∈ seen then dedup.go seen es
      else e :: dedup.go (e.reqId :: seen) es

/-- Drop retries: keep the first occurrence of each request id. -/
def dedup (log : List Event) : List Event := dedup.go [] log

/-- `dedup` only ever drops events; it is a subsequence of the original.  This is
the direction that is actually true: deduplication can never invent a grant. -/
theorem dedup_go_sublist (seen : List Nat) (log : List Event) :
    (dedup.go seen log).Sublist log := by
  induction log generalizing seen with
  | nil => exact List.Sublist.refl []
  | cons e es ih =>
      unfold dedup.go
      split
      · exact List.Sublist.cons e (ih seen)
      · exact List.Sublist.cons_cons e (ih (e.reqId :: seen))

theorem dedup_sublist (log : List Event) : (dedup log).Sublist log :=
  dedup_go_sublist [] log

/-! ## 7. The honest durability theorem -/

/-- `IsPrefix p l`: `p` is a prefix of `l`, i.e. `l` is `p` followed by a suffix
(the part of the log that was not yet fsynced when the machine died). -/
def IsPrefix (p l : List Event) : Prop := ∃ suf, p ++ suf = l

theorem isPrefix_refl (l : List Event) : IsPrefix l l := ⟨[], List.append_nil l⟩

theorem isPrefix_take (l : List Event) (n : Nat) : IsPrefix (l.take n) l :=
  ⟨l.drop n, List.take_append_drop n l⟩

theorem isPrefix_trans {p q l : List Event} (h1 : IsPrefix p q) (h2 : IsPrefix q l) :
    IsPrefix p l := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨a ++ b, by rw [← List.append_assoc, ha, hb]⟩

theorem isPrefix_length {p l : List Event} (h : IsPrefix p l) : p.length ≤ l.length := by
  obtain ⟨suf, rfl⟩ := h
  rw [List.length_append]
  omega

/-- **Theorem 7 (crash bounded loss).** Let `fsynced` be the durable prefix of
the log and `acked` the full log the server had accepted.  The state recovered
from `fsynced` is safe, and it has granted no more seats than were acked.
Losing the un-fsynced suffix can only *lose* grants; it can never produce an
extra seat.  This is the exact sense in which "acked-but-not-fsynced requests are
lost but never cause overselling". -/
theorem crash_bounded_loss (target : Nat) (fsynced acked : List Event)
    (s0 : SecState) (hpre : IsPrefix fsynced acked) (h : Inv s0) :
    Inv (replay target fsynced s0)
      ∧ (replay target fsynced s0).taken ≤ (replay target acked s0).taken := by
  obtain ⟨suf, rfl⟩ := hpre
  refine ⟨replay_inv target fsynced s0 h, ?_⟩
  rw [replay_append]
  exact replay_mono target suf (replay target fsynced s0)

/-- **Theorem 7' (bounded durability loss, quantitative).** The number of grants
lost by a crash is at most the number of events in the lost suffix. -/
theorem crash_loss_bound (target : Nat) (fsynced suf : List Event) (s0 : SecState) :
    (replay target (fsynced ++ suf) s0).taken
      ≤ (replay target fsynced s0).taken + suf.length := by
  rw [replay_append]
  exact foldl_apply_taken_le target suf (replay target fsynced s0)

/-- The recovered state is always a lower bound on the acked state, in the
precise sense that it never grants more.  Restated as the WAL "no phantom
grants" property, quantified over every crash point. -/
theorem no_phantom_grants (target : Nat) (log : List Event) (s0 : SecState) :
    ∀ n, (replay target (log.take n) s0).taken ≤ (replay target log s0).taken :=
  replay_take_le target log s0

/-- **Theorem 8 (recovery is itself crash-safe).** Recover, then crash again
partway through the second replay: still safe.  Idempotent safety under repeated
crashes. -/
theorem double_crash_safe (target : Nat) (log : List Event) (s0 : SecState)
    (n m : Nat) (h : Inv s0) :
    Inv (replay target ((log.drop n).take m) (replay target (log.take n) s0)) := by
  refine replay_inv target _ _ ?_
  exact replay_prefix_safe target log s0 n h

/-! ## 8. Two machine-checked negative results

The task asks for `replay (dedup log) = replay log` ("retries are harmless").
For the specified `apply` this is **false**, and the reason is a real design bug,
not a proof artefact: `apply` grants on log *position*, so a retry that arrives
while seats remain is charged a second seat.  We machine-check the refutation
instead of asserting the theorem. -/

/-- A log containing one request and its retry. -/
def logDup : List Event := [⟨0, 10, 7⟩, ⟨0, 10, 7⟩]

/-- **Negative result 1.** With two free seats, the full log grants the same
request twice (taken = 2) while the deduplicated log grants it once (taken = 1).
So `replay (dedup log) s0 = replay log s0` fails, and `dedup_idempotent` as
literally stated is not a theorem. -/
theorem dedup_not_replay_preserving :
    (replay 7 (dedup logDup) ⟨2, 0⟩).taken ≠ (replay 7 logDup ⟨2, 0⟩).taken := by
  decide

/-- The two seat counts, explicitly: 1 for the deduplicated log, 2 for the raw
log.  This is the exact arithmetic of the double charge. -/
theorem dedup_charges_differ :
    (replay 7 (dedup logDup) ⟨2, 0⟩).taken = 1
      ∧ (replay 7 logDup ⟨2, 0⟩).taken = 2 := by
  decide

/-- **Negative result 2.** `replay_dedup_stable` is also false for this `apply`.
Replaying the *deduplicated* log twice keeps granting seats: the first pass
leaves one seat free, and the second pass hands it to the very same request that
was already served.  So "replay is a fixed point" cannot be had from log
filtering; it needs the stateful grant decision of section 9. -/
theorem replay_dedup_not_stable :
    (replay 7 (dedup logDup) (replay 7 (dedup logDup) ⟨2, 0⟩)).taken
      ≠ (replay 7 (dedup logDup) ⟨2, 0⟩).taken := by
  decide

/-! ## 9. The fix: grant decisions keyed on request id -/

/-- Seat state that also remembers every request id already processed for this
section.  This is the idempotency table a real system keeps; it is what makes a
client retry a no-op. -/
structure DState where
  cap : Nat
  taken : Nat
  seen : List Nat
deriving DecidableEq, Repr

/-- Safety for the stateful model. -/
def InvD (s : DState) : Prop := s.taken ≤ s.cap

/-- Stateful grant step.  If the event does not target this section, nothing
happens.  If its request id was already processed, it is a no-op (this is the
retry guard).  Otherwise the request id is recorded, and a seat is taken only if
one is free. -/
def applyD (target : Nat) (s : DState) (e : Event) : DState :=
  if e.sec = target then
    if e.reqId ∈ s.seen then s
    else if s.taken < s.cap then ⟨s.cap, s.taken + 1, e.reqId :: s.seen⟩
    else ⟨s.cap, s.taken, e.reqId :: s.seen⟩
  else s

/-- Stateful replay. -/
def replayD (target : Nat) (log : List Event) (s0 : DState) : DState :=
  log.foldl (applyD target) s0

theorem applyD_not_target (target : Nat) (s : DState) (e : Event) (h : e.sec ≠ target) :
    applyD target s e = s := by
  unfold applyD; rw [if_neg h]

/-- **The retry guard.** An event whose request id has already been processed is
a complete no-op, whatever the seat situation. -/
theorem applyD_seen_noop (target : Nat) (s : DState) (e : Event) (h : e.reqId ∈ s.seen) :
    applyD target s e = s := by
  unfold applyD
  by_cases hsec : e.sec = target
  · rw [if_pos hsec, if_pos h]
  · rw [if_neg hsec]

/-- Exact characterisation of the idempotency table after one step: it either
stays the same or grows by exactly the event's request id, and only if the event
targeted this section. -/
theorem mem_applyD_seen (target : Nat) (s : DState) (e : Event) (r : Nat) :
    r ∈ (applyD target s e).seen ↔ r ∈ s.seen ∨ (r = e.reqId ∧ e.sec = target) := by
  unfold applyD
  split
  · rename_i hsec
    split
    · rename_i hmem
      exact ⟨fun h => Or.inl h, fun h => h.elim id (fun h' => h'.1 ▸ hmem)⟩
    · rename_i hmem
      have key : ∀ t : Nat,
          r ∈ ({ cap := s.cap, taken := t, seen := e.reqId :: s.seen } : DState).seen
            ↔ r ∈ s.seen ∨ (r = e.reqId ∧ e.sec = target) := by
        intro t
        simp only [List.mem_cons]
        exact ⟨fun h => h.elim (fun h' => Or.inr ⟨h', hsec⟩) Or.inl,
               fun h => h.elim Or.inr (fun h' => Or.inl h'.1)⟩
      split
      · exact key _
      · exact key _
  · rename_i hsec
    exact ⟨fun h => Or.inl h, fun h => h.elim id (fun h' => absurd h'.2 hsec)⟩

theorem applyD_seen_mono (target : Nat) (s : DState) (e : Event) :
    ∀ r ∈ s.seen, r ∈ (applyD target s e).seen :=
  fun r hr => (mem_applyD_seen target s e r).mpr (Or.inl hr)

theorem applyD_seen_self (target : Nat) (s : DState) (e : Event)
    (hsec : e.sec = target) : e.reqId ∈ (applyD target s e).seen :=
  (mem_applyD_seen target s e e.reqId).mpr (Or.inr ⟨rfl, hsec⟩)

theorem applyD_cap (target : Nat) (s : DState) (e : Event) :
    (applyD target s e).cap = s.cap := by
  unfold applyD
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

theorem applyD_taken_le (target : Nat) (s : DState) (e : Event) :
    s.taken ≤ (applyD target s e).taken := by
  unfold applyD
  split
  · split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_succ _
      · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem applyD_inv (target : Nat) (s : DState) (e : Event) (h : InvD s) :
    InvD (applyD target s e) := by
  unfold InvD at *
  unfold applyD
  split
  · split
    · exact h
    · split
      · rename_i hcap
        show s.taken + 1 ≤ s.cap
        omega
      · exact h
  · exact h

theorem foldl_applyD_inv (target : Nat) (log : List Event) (s : DState) (h : InvD s) :
    InvD (log.foldl (applyD target) s) := by
  induction log generalizing s with
  | nil => exact h
  | cons e es ih => exact ih (applyD target s e) (applyD_inv target s e h)

/-- Replay never oversells in the stateful model. -/
theorem replayD_inv (target : Nat) (log : List Event) (s0 : DState) (h : InvD s0) :
    InvD (replayD target log s0) :=
  foldl_applyD_inv target log s0 h

/-- Checkpoint soundness for the stateful model. -/
theorem replayD_append (target : Nat) (l1 l2 : List Event) (s0 : DState) :
    replayD target (l1 ++ l2) s0 = replayD target l2 (replayD target l1 s0) :=
  List.foldl_append ..

theorem foldl_applyD_seen_mono (target : Nat) (log : List Event) (s : DState) :
    ∀ r ∈ s.seen, r ∈ (log.foldl (applyD target) s).seen := by
  induction log generalizing s with
  | nil => intro r hr; exact hr
  | cons e es ih =>
      intro r hr
      exact ih (applyD target s e) r (applyD_seen_mono target s e r hr)

theorem foldl_applyD_seen_self (target : Nat) :
    ∀ (log : List Event) (s : DState) (e : Event),
      e ∈ log → e.sec = target → e.reqId ∉ s.seen →
      e.reqId ∈ (log.foldl (applyD target) s).seen := by
  intro log
  induction log with
  | nil => intro s e he _ _; exact absurd he (by simp)
  | cons f fs ih =>
      intro s e he hsec hmem
      rw [List.foldl_cons]
      rcases List.mem_cons.mp he with heq | hlt
      · subst heq
        exact foldl_applyD_seen_mono target fs (applyD target s e) e.reqId
          (applyD_seen_self target s e hsec)
      · by_cases hf : f.reqId ∈ s.seen
        · rw [applyD_seen_noop target s f hf]
          exact ih s e hlt hsec hmem
        · by_cases hfsec : f.sec = target
          · by_cases hsame : e.reqId = f.reqId
            · rw [hsame]
              exact foldl_applyD_seen_mono target fs (applyD target s f) f.reqId
                (applyD_seen_self target s f hfsec)
            · have hmem' : e.reqId ∉ (applyD target s f).seen := by
                rw [mem_applyD_seen]
                rintro (h | ⟨h1, _⟩)
                · exact hmem h
                · exact hsame h1
              exact ih (applyD target s f) e hlt hsec hmem'
          · rw [applyD_not_target target s f hfsec]
            exact ih s e hlt hsec hmem

/-- **Theorem 7'' (the subset relation, stateful model).** Every request id
granted by replaying the fsynced prefix is also granted by replaying the full
acked log: the crash loses grants but can never invent one.  This is the
set-level form of `crash_bounded_loss`. -/
theorem crash_granted_subset (target : Nat) (fsynced suf : List Event) (s0 : DState) :
    ∀ r ∈ (replayD target fsynced s0).seen, r ∈ (replayD target (fsynced ++ suf) s0).seen := by
  intro r hr
  rw [replayD_append]
  exact foldl_applyD_seen_mono target suf (replayD target fsynced s0) r hr


/-- **Retry idempotency, unconditional.** Appending a retry of a request that
already targeted this section never changes the recovered state -- whatever the
seat situation, and whatever else is in the log. -/
theorem replayD_retry_noop (target : Nat) (log : List Event) (s0 : DState) (e : Event)
    (h : ∃ e' ∈ log, e'.reqId = e.reqId ∧ e'.sec = target) :
    replayD target (log ++ [e]) s0 = replayD target log s0 := by
  obtain ⟨e', he', hrid, hsec'⟩ := h
  rw [replayD_append]
  have hmem : e.reqId ∈ (replayD target log s0).seen := by
    by_cases hg : e'.reqId ∈ s0.seen
    · rw [← hrid]
      exact foldl_applyD_seen_mono target log s0 e'.reqId hg
    · have hm := foldl_applyD_seen_self target log s0 e' he' hsec' hg
      rwa [hrid] at hm
  show (([e]).foldl (applyD target) (replayD target log s0)) = _
  rw [List.foldl_cons, List.foldl_nil, applyD_seen_noop target _ e hmem]

/-! ### Deduplicating a single section's log -/

/-- Keep the first occurrence of each request id *among events targeting
`target`*, and keep every other event untouched.  Events for other sections do
not touch this section's state, so they need no deduplication. -/
def dedupT.go (target : Nat) (seen : List Nat) : List Event → List Event
  | [] => []
  | e :: es =>
      if e.sec = target ∧ e.reqId ∈ seen then dedupT.go target seen es
      else if e.sec = target then e :: dedupT.go target (e.reqId :: seen) es
      else e :: dedupT.go target seen es

def dedupT (target : Nat) (log : List Event) : List Event := dedupT.go target [] log

/-- **Theorem 9 (retries are harmless, stateful model).** With the request-id
guard in the grant decision, replaying the deduplicated log recovers exactly the
same state as replaying the raw log.  This is the statement that section 8 showed
is FALSE for the positional `apply`, and it is true here because the guard lives
in the grant decision rather than in a post-hoc filter. -/
theorem replayD_dedup_eq (target : Nat) (log : List Event) (s0 : DState) :
    replayD target (dedupT target log) s0 = replayD target log s0 := by
  have key : ∀ (log : List Event) (seen : List Nat) (s : DState),
      (∀ r ∈ seen, r ∈ s.seen) →
      log.foldl (applyD target) s = (dedupT.go target seen log).foldl (applyD target) s := by
    intro log
    induction log with
    | nil => intro seen s _; rfl
    | cons e es ih =>
        intro seen s hseen
        by_cases htgt : e.sec = target
        · by_cases hmem : e.reqId ∈ seen
          · have h1 : e.reqId ∈ s.seen := hseen _ hmem
            rw [List.foldl_cons, applyD_seen_noop target s e h1]
            show es.foldl (applyD target) s = _
            rw [show dedupT.go target seen (e :: es) = dedupT.go target seen es by
              simp [dedupT.go, htgt, hmem]]
            exact ih seen s hseen
          · rw [List.foldl_cons]
            rw [show dedupT.go target seen (e :: es)
                  = e :: dedupT.go target (e.reqId :: seen) es by
              simp [dedupT.go, htgt, hmem]]
            rw [List.foldl_cons]
            refine ih (e.reqId :: seen) (applyD target s e) ?_
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hr
            · exact applyD_seen_self target s e htgt
            · exact applyD_seen_mono target s e r (hseen r hr)
        · rw [List.foldl_cons, applyD_not_target target s e htgt]
          show es.foldl (applyD target) s = _
          rw [show dedupT.go target seen (e :: es) = e :: dedupT.go target seen es by
            simp [dedupT.go, htgt]]
          rw [List.foldl_cons, applyD_not_target target s e htgt]
          exact ih seen s hseen
  exact (key log [] s0 (by simp)).symm

/-- Corollary: the deduplicated log is safe to replay. -/
theorem replayD_dedup_inv (target : Nat) (log : List Event) (s0 : DState)
    (h : InvD s0) : InvD (replayD target (dedupT target log) s0) :=
  replayD_inv target _ s0 h

/-- Corollary: a log consisting only of one request and its retries recovers to
the same state as the single request.  The concrete flash-sale double-click case. -/
theorem replayD_double_click (target : Nat) (e : Event) (s0 : DState) :
    replayD target [e, e] s0 = replayD target [e] s0 := by
  rw [show [e, e] = [e] ++ [e] from rfl, replayD_append]
  show (([e]).foldl (applyD target) (replayD target [e] s0)) = _
  by_cases hsec : e.sec = target
  · have hmem : e.reqId ∈ (replayD target [e] s0).seen := by
      unfold replayD
      rw [List.foldl_cons, List.foldl_nil]
      by_cases hg : e.reqId ∈ s0.seen
      · exact applyD_seen_mono target s0 e e.reqId hg
      · exact applyD_seen_self target s0 e hsec
    rw [List.foldl_cons, List.foldl_nil, applyD_seen_noop target _ e hmem]
  · rw [List.foldl_cons, List.foldl_nil, applyD_not_target target _ e hsec]

/-- The stateful model is at least as strong as the positional one on capacity:
a section never grants more than `cap`, no matter what the log contains. -/
theorem replayD_never_oversells (target : Nat) (log : List Event) (s0 : DState)
    (h : InvD s0) : (replayD target log s0).taken ≤ (replayD target log s0).cap :=
  replayD_inv target log s0 h

theorem foldl_applyD_cap (target : Nat) (log : List Event) (s : DState) :
    (log.foldl (applyD target) s).cap = s.cap := by
  induction log generalizing s with
  | nil => rfl
  | cons e es ih => rw [List.foldl_cons, ih, applyD_cap]

/-- **Capacity is permanent.** The section's capacity never changes during
replay, so a section that has filled up stays full forever: no refund path can
appear by accident in the replay logic. -/
theorem replayD_cap_constant (target : Nat) (log : List Event) (s0 : DState) :
    (replayD target log s0).cap = s0.cap :=
  foldl_applyD_cap target log s0

end Recovery
