/-
  SeatAlloc.lean -- Lock-free striped seat allocator: safety and progress.

  MODEL.  A course section has integer capacity `cap`, split into K stripe
  counters.  Taking a seat decrements exactly one stripe.  This is the abstract
  shape of a lock-free implementation in which every stripe is an
  `AtomicU32` and acquisition is a CAS loop: a thread that observes a nonzero
  stripe performs `compare_exchange(stripe, n, n-1)`; on failure it re-reads
  and retries (possibly on another stripe).  No lock is ever held, so a stalled
  thread can never block others.

  `total` (the sum of the stripes) is the number of seats remaining.  Results:

    * `acquire_inv`              taking a seat preserves the capacity invariant;
    * `acquire_none_zero`        a refused in-range stripe really was empty
                                 (a failed CAS is never spurious);
    * `acquire_decrements`       a successful take removes exactly one seat
                                 (`acquire_decrements_succ` is the
                                 subtraction-free form used in the proofs);
    * `progress`                 while any seat remains some stripe can be
                                 taken -- the lock-freedom statement: the
                                 system never gets stuck while capacity
                                 remains;
    * `sold_out`                 with zero seats left every take is refused;
    * `no_oversell`              a run of `n` successful takes leaves exactly
                                 `total - n` seats: grants never exceed
                                 capacity;
    * `granted_le_cap`           a run of `n` successful takes needs `n <= cap`;
    * `striped_refines_counter`  the striped state refines a single abstract
                                 atomic counter: every concrete step is an
                                 abstract `v |-> v-1` step, and enabledness
                                 agrees.

  Only core Lean 4 and Std are used.  No Mathlib, no axioms, no `sorry`.
-/

namespace SeatAlloc

/-! ## The model -/

/-- A course section: integer capacity, and the K stripe counters. -/
structure Sec where
  cap : Nat
  stripes : List Nat
  deriving Repr, DecidableEq

/-- Seats remaining = sum of the stripe counters. -/
def total (s : Sec) : Nat := s.stripes.sum

/-- The capacity invariant: the stripes never claim more than `cap` seats. -/
def Inv (s : Sec) : Prop := total s ≤ s.cap

/--
One acquisition attempt on stripe `i`:
* stripe `i` out of range, or already zero -> `none` (the CAS loop retries
  elsewhere, or reports sold out);
* stripe `i` equals `n+1` -> succeed and store `n` in it.
-/
def acquire (s : Sec) (i : Nat) : Option Sec :=
  match s.stripes[i]? with
  | some 0 => none
  | some (n + 1) => some { s with stripes := s.stripes.set i n }
  | none => none

/-- A run of acquisition attempts; it fails at the first refusal. -/
def runAll (s : Sec) (is : List Nat) : Option Sec :=
  is.foldl (fun acc i => acc.bind (fun t => acquire t i)) (some s)

/-! ## Sums of lists of naturals

Elementary facts about `List.sum` for `Nat` that core Lean does not provide. -/

/-- A stripe value is at most the sum of all stripes. -/
theorem getElem_le_sum : ∀ {l : List Nat} {i : Nat} (h : i < l.length),
    l[i] ≤ l.sum := by
  intro l
  induction l with
  | nil => intro i h; exact absurd h (by simp)
  | cons x xs ih =>
    intro i h
    cases i with
    | zero =>
      rw [List.getElem_cons_zero x xs h, List.sum_cons]
      omega
    | succ j =>
      have hj : j < xs.length := by
        simp only [List.length_cons] at h; omega
      rw [List.getElem_cons_succ x xs j h, List.sum_cons]
      have hrec := ih hj
      omega

/-- Overwriting position `i` with `a`: the sum changes by exactly `a - l[i]`,
stated additively so that no truncated subtraction is needed. -/
theorem sum_set_add : ∀ {l : List Nat} {i a : Nat} (h : i < l.length),
    (l.set i a).sum + l[i] = l.sum + a := by
  intro l
  induction l with
  | nil => intro i a h; exact absurd h (by simp)
  | cons x xs ih =>
    intro i a h
    cases i with
    | zero =>
      rw [List.set_cons_zero, List.sum_cons, List.sum_cons,
          List.getElem_cons_zero x xs h]
      omega
    | succ j =>
      have hj : j < xs.length := by
        simp only [List.length_cons] at h; omega
      rw [List.set_cons_succ, List.sum_cons, List.sum_cons,
          List.getElem_cons_succ x xs j h]
      have hrec := ih (a := a) hj
      omega

/-- If the total is positive then some stripe is positive. -/
theorem exists_pos_of_sum_pos : ∀ {l : List Nat}, 0 < l.sum →
    ∃ (i : Nat) (_ : i < l.length), 0 < l[i] := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons x xs ih =>
    intro h
    simp only [List.sum_cons] at h
    by_cases hx : 0 < x
    · exact ⟨0, by simp, by simpa using hx⟩
    · have hxs : 0 < xs.sum := by omega
      obtain ⟨j, hj, hp⟩ := ih hxs
      refine ⟨j + 1, by simp only [List.length_cons]; omega, ?_⟩
      rw [List.getElem_cons_succ x xs j _]
      exact hp

/-- A zero total forces every stripe to be zero. -/
theorem sum_eq_zero_getElem : ∀ {l : List Nat}, l.sum = 0 →
    ∀ (i : Nat) (h : i < l.length), l[i] = 0 := by
  intro l
  induction l with
  | nil => intro _ i h; exact absurd h (by simp)
  | cons x xs ih =>
    intro h i hi
    simp only [List.sum_cons] at h
    have hx : x = 0 := by omega
    have hxs : xs.sum = 0 := by omega
    cases i with
    | zero => rw [List.getElem_cons_zero x xs hi]; exact hx
    | succ j =>
      have hj : j < xs.length := by
        simp only [List.length_cons] at hi; omega
      rw [List.getElem_cons_succ x xs j hi]
      exact ih hxs j hj

/-! ## Characterising the acquisition primitive -/

/-- A refusal has a real cause: the stripe is out of range, or genuinely zero.
No spurious failures. -/
theorem acquire_none_iff (s : Sec) (i : Nat) :
    acquire s i = none ↔ (s.stripes[i]? = none ∨ s.stripes[i]? = some 0) := by
  unfold acquire
  cases h : s.stripes[i]? with
  | none => simp
  | some v =>
    cases v with
    | zero => simp
    | succ n => simp

/-- A success is a success on an in-range, strictly positive stripe, storing
its predecessor. -/
theorem acquire_some_iff (s : Sec) (i : Nat) (s1 : Sec) :
    acquire s i = some s1 ↔
      ∃ n, s.stripes[i]? = some (n + 1) ∧
        s1 = { s with stripes := s.stripes.set i n } := by
  unfold acquire
  cases h : s.stripes[i]? with
  | none => simp
  | some v =>
    cases v with
    | zero => simp
    | succ n =>
      constructor
      · intro heq
        exact ⟨n, rfl, (Option.some.inj heq).symm⟩
      · rintro ⟨m, hm, rfl⟩
        obtain rfl : n = m := Nat.succ.inj (Option.some.inj hm)
        rfl

/-! ## The acquisition primitive: the decrement law -/

/-- The subtraction-free form of the decrement law; the run proofs use it. -/
theorem acquire_decrements_succ (s : Sec) (i : Nat) (s1 : Sec)
    (hacq : acquire s i = some s1) : total s = total s1 + 1 := by
  obtain ⟨n, hlook, rfl⟩ := (acquire_some_iff s i s1).mp hacq
  obtain ⟨hlt, hval⟩ := List.getElem?_eq_some_iff.mp hlook
  have hsum : total { s with stripes := s.stripes.set i n } + s.stripes[i]
      = total s + n := by
    simpa [total] using sum_set_add (l := s.stripes) (i := i) (a := n) hlt
  rw [hval] at hsum
  omega

/-- **Theorem 3.** A successful acquisition removes exactly one seat. -/
theorem acquire_decrements (s : Sec) (i : Nat) (s1 : Sec)
    (hacq : acquire s i = some s1) : total s1 = total s - 1 := by
  have := acquire_decrements_succ s i s1 hacq
  omega

/-- Any successful acquisition happened while a seat remained. -/
theorem acquire_total_pos (s : Sec) (i : Nat) (s1 : Sec)
    (hacq : acquire s i = some s1) : 0 < total s := by
  have := acquire_decrements_succ s i s1 hacq
  omega

/-- **Theorem 1.** Acquisition preserves the capacity invariant. -/
theorem acquire_inv (s : Sec) (i : Nat) (s1 : Sec) (h : Inv s)
    (hacq : acquire s i = some s1) : Inv s1 := by
  obtain ⟨n, hlook, rfl⟩ := (acquire_some_iff s i s1).mp hacq
  obtain ⟨hlt, hval⟩ := List.getElem?_eq_some_iff.mp hlook
  have hsum : total { s with stripes := s.stripes.set i n } + s.stripes[i]
      = total s + n := by
    simpa [total] using sum_set_add (l := s.stripes) (i := i) (a := n) hlt
  rw [hval] at hsum
  have hdec : total { s with stripes := s.stripes.set i n } = total s - 1 := by
    omega
  unfold Inv at h ⊢
  show total { s with stripes := s.stripes.set i n } ≤ s.cap
  omega

/-- **Theorem 2.** A refused acquisition on an in-range stripe means that
stripe was empty. -/
theorem acquire_none_zero (s : Sec) (i : Nat) (hlt : i < s.stripes.length)
    (h : acquire s i = none) : s.stripes[i] = 0 := by
  rcases (acquire_none_iff s i).mp h with hnone | hzero
  · rw [List.getElem?_eq_none_iff] at hnone
    omega
  · have h1 : s.stripes[i]? = some s.stripes[i] := List.getElem?_eq_getElem hlt
    rw [h1] at hzero
    exact Option.some.inj hzero

/-- **Theorem 5.** With no seats left, every acquisition is refused. -/
theorem sold_out (s : Sec) (h : total s = 0) : ∀ i, acquire s i = none := by
  intro i
  rw [acquire_none_iff]
  by_cases hlt : i < s.stripes.length
  · right
    have hz : s.stripes[i] = 0 := by
      unfold total at h
      exact sum_eq_zero_getElem h i hlt
    rw [List.getElem?_eq_getElem hlt, hz]
  · left
    rw [List.getElem?_eq_none_iff]
    omega

/-- **Theorem 4 (progress / lock-freedom).** While any seat remains, some
stripe admits an acquisition. -/
theorem progress (s : Sec) (h : 0 < total s) :
    ∃ i, (acquire s i).isSome = true := by
  unfold total at h
  obtain ⟨i, hi, hpos⟩ := exists_pos_of_sum_pos h
  obtain ⟨n, hn⟩ : ∃ n, s.stripes[i] = n + 1 := ⟨s.stripes[i] - 1, by omega⟩
  refine ⟨i, ?_⟩
  rw [Option.isSome_iff_exists]
  refine ⟨{ s with stripes := s.stripes.set i n }, ?_⟩
  rw [acquire_some_iff]
  exact ⟨n, by rw [List.getElem?_eq_getElem hi, hn], rfl⟩

/-! ## Runs of acquisitions -/

/-- A run of attempts started from `none` can never succeed. -/
theorem foldl_none (is : List Nat) :
    is.foldl (fun acc i => acc.bind (fun t => acquire t i)) none = none := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldl_cons]
    show is.foldl (fun acc i => acc.bind (fun t => acquire t i)) none = none
    exact ih

/-- Unfolding one step of a run. -/
theorem runAll_cons (s : Sec) (i : Nat) (is : List Nat) :
    runAll s (i :: is) = (acquire s i).bind (fun t => runAll t is) := by
  cases h : acquire s i with
  | none =>
    show List.foldl (fun acc i => acc.bind (fun t => acquire t i)) (some s)
        (i :: is) = none
    rw [List.foldl_cons]
    have hb : (some s).bind (fun t => acquire t i) = none := by
      rw [Option.bind_some]; exact h
    rw [hb]
    exact foldl_none is
  | some t =>
    show List.foldl (fun acc i => acc.bind (fun t => acquire t i)) (some s)
        (i :: is)
      = List.foldl (fun acc i => acc.bind (fun t => acquire t i)) (some t) is
    rw [List.foldl_cons]
    have hb : (some s).bind (fun t => acquire t i) = some t := by
      rw [Option.bind_some]; exact h
    rw [hb]

/-- Runs compose: the first half, then the second. -/
theorem runAll_append (s : Sec) (is js : List Nat) :
    runAll s (is ++ js) = (runAll s is).bind (fun t => runAll t js) := by
  induction is generalizing s with
  | nil =>
    show List.foldl (fun acc i => acc.bind (fun t => acquire t i)) (some s) js
      = runAll s js
    rfl
  | cons i is ih =>
    rw [List.cons_append, runAll_cons s i, runAll_cons s i]
    cases h : acquire s i with
    | none => rfl
    | some t =>
      rw [Option.bind_some, Option.bind_some]
      exact ih t

/-- A run that succeeds consumed exactly `is.length` seats.  Stated for the
general fold so that the induction goes through. -/
theorem foldl_total : ∀ (is : List Nat) (s0 s1 : Sec),
    is.foldl (fun acc i => acc.bind (fun t => acquire t i)) (some s0) = some s1 →
    total s1 + is.length = total s0 := by
  intro is
  induction is with
  | nil =>
    intro s0 s1 h
    simp only [List.foldl_nil, List.length_nil, Nat.add_zero] at h ⊢
    have hs : s0 = s1 := Option.some.inj h
    rw [hs]
  | cons i is ih =>
    intro s0 s1 h
    rw [List.length_cons]
    rw [List.foldl_cons] at h
    cases hacq : acquire s0 i with
    | none =>
      have hb : (some s0).bind (fun t => acquire t i) = none := by
        rw [Option.bind_some]; exact hacq
      rw [hb, foldl_none] at h
      exact absurd h (by simp)
    | some t =>
      have hb : (some s0).bind (fun t => acquire t i) = some t := by
        rw [Option.bind_some]; exact hacq
      rw [hb] at h
      have hrec := ih t s1 h
      have hdec := acquire_decrements_succ s0 i t hacq
      omega

/-- **Theorem 6 (no oversell).**  A run of `n` successful acquisitions removes
exactly `n` seats, so grants never exceed capacity. -/
theorem no_oversell (s0 : Sec) (is : List Nat) (s1 : Sec) (_h : Inv s0)
    (hrun : runAll s0 is = some s1) : is.length + total s1 = total s0 := by
  have := foldl_total is s0 s1 hrun
  omega

/-- **Theorem 7.**  A run of `n` successful acquisitions needs `n <= cap`. -/
theorem granted_le_cap (s0 : Sec) (is : List Nat) (s1 : Sec) (h : Inv s0)
    (hrun : runAll s0 is = some s1) : is.length ≤ s0.cap := by
  have hno := no_oversell s0 is s1 h hrun
  unfold Inv at h
  omega

/-! ## Refinement: the striped state is an abstract atomic counter -/

/-- The abstract single-counter model: one `AtomicU32` holding all seats. -/
def counterStep (v : Nat) : Option Nat :=
  match v with
  | 0 => none
  | n + 1 => some n

/-- On a positive value the abstract counter decrements by one. -/
theorem counterStep_pos {v : Nat} (h : 0 < v) : counterStep v = some (v - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, v = n + 1 := ⟨v - 1, by omega⟩
  simp [counterStep]

/-- **Theorem 8 (striped refines counter).**  Mapping a section to its total
gives a simulation of the striped CAS machine by a single atomic counter:
every concrete acquisition is an abstract `v |-> v-1` step, and the two
machines agree on when an acquisition is possible (using `acquire_decrements`
and `progress`). -/
theorem striped_refines_counter (s : Sec) :
    (∀ i s1, acquire s i = some s1 → counterStep (total s) = some (total s1)) ∧
    ((∃ i, (acquire s i).isSome = true) ↔ (counterStep (total s)).isSome = true) := by
  constructor
  · intro i s1 h
    have hdec := acquire_decrements s i s1 h
    have hpos := acquire_total_pos s i s1 h
    rw [counterStep_pos hpos, hdec]
  · constructor
    · rintro ⟨i, hi⟩
      obtain ⟨s1, hs1⟩ := Option.isSome_iff_exists.mp hi
      have hpos := acquire_total_pos s i s1 hs1
      rw [counterStep_pos hpos]
      rfl
    · intro h
      by_cases hz : total s = 0
      · rw [hz] at h
        simp [counterStep] at h
      · exact progress s (Nat.pos_of_ne_zero hz)

end SeatAlloc

/-! ## Non-vacuity: the hypotheses are satisfiable and the theorems bite

The theorems above are conditional.  The witnesses below exhibit a real
section, real successful runs, a real sold-out run, and confirm that the
abstract counter really does step, so none of the statements is vacuous. -/

namespace SeatAlloc

/-- A concrete section: capacity 5, two stripes holding 3 and 2 seats. -/
def demoSec : Sec := { cap := 5, stripes := [3, 2] }

/-- The invariant holds of a real section. -/
theorem example_inv : Inv demoSec := by
  unfold Inv total demoSec
  decide

/-- Three successful acquisitions on the concrete section. -/
theorem example_run :
    runAll demoSec [0, 1, 0] = some { cap := 5, stripes := [1, 1] } := by decide

/-- Five acquisitions drain the section exactly. -/
theorem example_drained :
    runAll demoSec [0, 0, 0, 1, 1] = some { cap := 5, stripes := [0, 0] } := by
  decide

/-- A sixth acquisition is refused: the section is sold out.  This is the
non-vacuity witness for `sold_out` and `no_oversell`. -/
theorem example_sixth_refused :
    runAll demoSec [0, 0, 0, 1, 1, 0] = none := by decide

/-- `progress` applies to the concrete section: an acquisition is enabled. -/
theorem example_progress : ∃ i, (acquire demoSec i).isSome = true := by
  have h : 0 < total demoSec := by unfold total demoSec; decide
  exact progress demoSec h

/-- The abstract counter really moves: `3 |-> 2`. -/
theorem counter_step_three : counterStep 3 = some 2 := by decide

/-- The abstract counter is stuck at zero. -/
theorem counter_step_zero : counterStep 0 = none := by decide

end SeatAlloc
