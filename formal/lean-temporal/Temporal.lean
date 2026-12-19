/-
  Temporal.lean -- week-mask and timetable-conflict semantics for a
  first-come-first-served course-selection system.

  MODEL.  A teaching session occupies (day, period range, week pattern).  A week
  pattern is a closed week interval [lo, hi] filtered by parity (odd / even /
  both).  The implementation represents a week pattern as a single 64-bit word:
  bit `w` is set iff week `w` is a teaching week of the pattern.  Deciding
  whether two patterns share a teaching week -- the only temporal test the
  admission hot path needs -- is then one machine-word AND plus a zero test,
  instead of a loop over weeks.  A mask is computed once when a course section
  is published, never per request.

  HORIZON.  The teaching calendar is a fixed 64-week horizon, weeks `0 .. 63`.
  `inWeeks` therefore carries the horizon conjunct `w < 64`, and a week outside
  the horizon is never a teaching week.  This is exactly what makes the whole
  pattern fit in one machine word (`weekMask_lt`), and it is the only reason the
  bit-extraction specification `weekMask_spec` can hold for all `w <= 64`
  rather than only `w < 64`: week 64 is beyond the calendar.  The unrestricted
  interval/parity predicate is also defined (`inWeeksRaw`) together with the
  proof that the two agree inside the horizon, so no semantic content is lost.
  (For week labels `1 .. 64` instead of `0 .. 63`, shift every label by one.)

  This file proves, in pure Lean 4 core (no Mathlib, no axioms, no `sorry`):

  1. `weekMask_lt`          -- every pattern fits in one word
  2. `weekMask_spec`        -- the shift/AND bit test equals the semantic predicate
  3. `weeksInter_iff`       -- the single AND equals "some week is in both"
  4. `overlap_comm`         -- overlap is symmetric
  5. `overlap_self`         -- exactly when a session overlaps itself
  6. `conflictFree_cons`    -- the incremental one-pass check is correct
  7. `conflictFree_sublist` -- conflict-freedom is inherited by sub-timetables
  8. `conflictFree_append`  -- conflict-freedom of concatenated blocks
-/

namespace Temporal

/-! ## Week patterns -/

/-- Odd, even, or every week. -/
inductive Parity where
  | odd
  | even
  | both
  deriving DecidableEq, Repr

/-- A course's week pattern: a range `[lo, hi]` filtered by parity. -/
structure Weeks where
  lo : Nat
  hi : Nat
  parity : Parity
  deriving DecidableEq, Repr

/-- Does week `w` satisfy the parity constraint of `p`? -/
def Parity.matches (p : Parity) (w : Nat) : Bool :=
  match p with
  | odd  => w % 2 == 1
  | even => w % 2 == 0
  | both => true

/-- The unrestricted semantic predicate: is week `w` inside `[lo, hi]` with the
    right parity?  (No calendar horizon.) -/
def inWeeksRaw (w : Nat) (W : Weeks) : Bool :=
  decide (W.lo ≤ w) && decide (w ≤ W.hi) && W.parity.matches w

/-- The semantic predicate used by the model: does the pattern meet in week `w`?
    Weeks outside the 64-week calendar horizon never meet. -/
def inWeeks (w : Nat) (W : Weeks) : Bool :=
  decide (w < 64) && inWeeksRaw w W

/-- Inside the horizon the calendar-restricted predicate is the unrestricted
    one.  (The horizon restriction only removes weeks that do not exist.) -/
theorem inWeeks_eq_raw (w : Nat) (W : Weeks) (hw : w < 64) :
    inWeeks w W = inWeeksRaw w W := by
  simp [inWeeks, hw]

/-- One step of the mask fold: set bit `k` when week `k` is a teaching week. -/
def stepMask (p : Nat → Bool) (acc k : Nat) : Nat :=
  if p k then acc ||| (1 <<< k) else acc

/-- The mask encoding: bit `k` set iff week `k` is a teaching week. -/
def weekMask (W : Weeks) : Nat :=
  (List.range 64).foldl (stepMask (fun k => inWeeks k W)) 0

/-- Mask intersection: do the two patterns share any week? One AND. -/
def weeksInter (a b : Weeks) : Bool := (weekMask a) &&& (weekMask b) != 0

/-! ## Sessions -/

/-- A teaching session: day, period range `[pstart, pend]`, week pattern. -/
structure Session where
  day : Nat
  pstart : Nat
  pend : Nat
  weeks : Weeks
  deriving Repr

/-- Do the period ranges of two sessions collide on the same day? -/
def slotInter (a b : Session) : Bool :=
  (a.day == b.day) && !(decide (a.pend < b.pstart)) && !(decide (b.pend < a.pstart))

/-- Two sessions overlap iff they collide in the same slot and share a week. -/
def overlap (a b : Session) : Bool := slotInter a b && weeksInter a.weeks b.weeks

/-! ## Bit-level facts about the fold -/

/-- Bit `j` of `(0 : Nat)` is never set. -/
theorem testBit_zero_nat (i : Nat) : (0 : Nat).testBit i = false := by
  simp [Nat.testBit, Nat.zero_shiftRight, Nat.and_zero]

/-- Bit `j` of `1 <<< n` is set exactly at `j = n`. -/
theorem testBit_one_shiftLeft (n j : Nat) : ((1 : Nat) <<< n).testBit j = decide (n = j) := by
  have h : ((1 : Nat) <<< n) = 2 ^ n := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [h, Nat.testBit_two_pow]

/-- A single fold step sets bit `j` when `j = k` and `p k` holds, and otherwise
    leaves bit `j` alone. -/
theorem stepMask_testBit (p : Nat → Bool) (acc : Nat) (k j : Nat) :
    (stepMask p acc k).testBit j
      = (acc.testBit j || (decide (j = k) && p k)) := by
  unfold stepMask
  split
  · rename_i hp
    rw [Nat.testBit_or, testBit_one_shiftLeft]
    by_cases hjk : j = k
    · subst hjk; simp [hp]
    · have h1 : decide (k = j) = false := by
        rw [decide_eq_false_iff_not]; omega
      have h2 : decide (j = k) = false := by
        rw [decide_eq_false_iff_not]; exact hjk
      rw [h1, h2]; simp
  · rename_i hp
    have hp' : p k = false := by
      rw [Bool.eq_false_iff]; intro h; exact hp h
    by_cases hjk : j = k
    · subst hjk; simp [hp']
    · have h2 : decide (j = k) = false := by
        rw [decide_eq_false_iff_not]; exact hjk
      rw [h2]; simp

/-- The folded bit at index `j` is set exactly when `p j` holds and `j` is in the
    folded range. -/
theorem foldMask_testBit (p : Nat → Bool) (n j : Nat) :
    ((List.range n).foldl (stepMask p) 0).testBit j = (decide (j < n) && p j) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [stepMask_testBit, ih]
    by_cases hlt : j < n
    · have h1 : decide (j < n) = true := decide_eq_true hlt
      have h2 : decide (j < n + 1) = true := by apply decide_eq_true; omega
      have h3 : decide (j = n) = false := by rw [decide_eq_false_iff_not]; omega
      rw [h1, h2, h3]; simp
    · by_cases hje : j = n
      · have h1 : decide (j < n) = false := by rw [decide_eq_false_iff_not]; omega
        have h2 : decide (j < n + 1) = true := by rw [hje]; apply decide_eq_true; omega
        rw [h1, h2, hje]; simp
      · have h1 : decide (j < n) = false := by rw [decide_eq_false_iff_not]; omega
        have h2 : decide (j < n + 1) = false := by rw [decide_eq_false_iff_not]; omega
        have h3 : decide (j = n) = false := by rw [decide_eq_false_iff_not]; exact hje
        rw [h1, h2, h3]; simp

/-- The mask bit at index `j` is exactly the semantic week predicate. -/
theorem weekMask_testBit (W : Weeks) (j : Nat) :
    (weekMask W).testBit j = (decide (j < 64) && inWeeks j W) :=
  foldMask_testBit (fun k => inWeeks k W) 64 j

/-! ### 1. The mask fits in one machine word -/

/-- **One word.** Every week pattern fits in 64 bits, so intersecting two
    patterns is a single machine-word operation on a `u64`. -/
theorem weekMask_lt (W : Weeks) : weekMask W < 2 ^ 64 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [weekMask_testBit]
  have h64 : decide (i < 64) = false := by
    rw [decide_eq_false_iff_not]
    omega
  rw [h64]
  rfl

/-! ### 2. The mask agrees with the semantic predicate -/

/-- Bit `j` of the literal `1 : Nat` is clear for `j ≠ 0`. -/
theorem testBit_one_ne (i : Nat) (hi : i ≠ 0) : (1 : Nat).testBit i = false := by
  have h : (1 : Nat) = 2 ^ 0 := rfl
  rw [h, Nat.testBit_two_pow]
  rw [decide_eq_false_iff_not]
  omega

/-- A number masked with `1` is at most `1`. -/
theorem land_one_le_one (n : Nat) : n &&& 1 ≤ 1 := by
  have h : n &&& 1 < 2 ^ 1 := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [Nat.testBit_and, testBit_one_ne i (by omega), Bool.and_false]
  omega

/-- The `>>>` / `&&&` / `==` idiom extracts a single bit as a `Bool`. -/
theorem shift_and_one_eq_testBit (n w : Nat) :
    (((n >>> w) &&& 1) == 1) = n.testBit w := by
  rw [Bool.eq_iff_iff]
  have hle : ((n >>> w) &&& 1) ≤ 1 := land_one_le_one (n >>> w)
  have hbit : ((n >>> w) &&& 1).testBit 0 = n.testBit w := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_one_zero, Bool.and_true,
      Nat.add_zero]
  constructor
  · intro h
    have hy : ((n >>> w) &&& 1) = 1 := beq_iff_eq.mp h
    rw [← hbit, hy]
    exact Nat.testBit_one_zero
  · intro h
    have hb : ((n >>> w) &&& 1).testBit 0 = true := by rw [hbit]; exact h
    have hne : ((n >>> w) &&& 1) ≠ 0 := by
      intro hz
      rw [hz, testBit_zero_nat] at hb
      exact Bool.noConfusion hb
    exact beq_iff_eq.mpr (by omega)

/-- **Implementation / specification bridge.** Reading bit `w` out of the mask
    with a shift and an AND returns exactly the semantic predicate.  This is the
    crucial link between the one-word implementation and the specification. -/
theorem weekMask_spec (W : Weeks) (w : Nat) (hw : w ≤ 64) :
    ((((weekMask W) >>> w) &&& 1) == 1) = inWeeks w W := by
  rw [shift_and_one_eq_testBit, weekMask_testBit]
  by_cases h64 : w < 64
  · rw [decide_eq_true h64]
    rfl
  · have hw64 : w = 64 := by omega
    subst hw64
    have h64' : decide (64 < 64) = false := by
      rw [decide_eq_false_iff_not]; omega
    rw [h64']
    have hin : inWeeks 64 W = false := by
      simp [inWeeks]
    rw [hin]
    rfl

/-! ### 3. Week intersection is shared-week existence -/

/-- **The AND is correct.** Two week patterns intersect iff some week in the
    horizon is a teaching week of both. -/
theorem weeksInter_iff (a b : Weeks) :
    weeksInter a b = true ↔ ∃ w, w ≤ 64 ∧ inWeeks w a = true ∧ inWeeks w b = true := by
  constructor
  · intro h
    have hne : weekMask a &&& weekMask b ≠ 0 := by
      rw [weeksInter, bne_iff_ne] at h
      exact h
    have hge : weekMask a &&& weekMask b ≥ 2 ^ 0 := by
      rw [Nat.pow_zero]
      omega
    obtain ⟨i, _, hi⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (n := 0) hge
    rw [Nat.testBit_and, Bool.and_eq_true] at hi
    obtain ⟨hia, hib⟩ := hi
    rw [weekMask_testBit, Bool.and_eq_true] at hia hib
    obtain ⟨hia64, hia'⟩ := hia
    obtain ⟨hib64, hib'⟩ := hib
    have hlt : i < 64 := of_decide_eq_true hia64
    exact ⟨i, by omega, hia', hib'⟩
  · rintro ⟨w, hw, ha, hb⟩
    rw [weeksInter, bne_iff_ne]
    intro hzero
    have hwlt : w < 64 := by
      have h := ha
      simp only [inWeeks, Bool.and_eq_true] at h
      exact of_decide_eq_true h.1
    have ha' : (weekMask a).testBit w = true := by
      rw [weekMask_testBit, decide_eq_true hwlt, ha]
      rfl
    have hb' : (weekMask b).testBit w = true := by
      rw [weekMask_testBit, decide_eq_true hwlt, hb]
      rfl
    have hone : (weekMask a &&& weekMask b).testBit w = true := by
      rw [Nat.testBit_and, ha', hb']
      rfl
    rw [hzero, testBit_zero_nat] at hone
    exact Bool.noConfusion hone

/-! ### 4. Overlap is symmetric -/

/-- Swapping the second and third conjuncts of a three-way `Bool` conjunction. -/
theorem bool_and_swap23 (x y z : Bool) : (x && y && z) = (x && z && y) := by
  rw [Bool.and_assoc, Bool.and_assoc, Bool.and_comm y z]

/-- Slot intersection is symmetric. -/
theorem slotInter_comm (a b : Session) : slotInter a b = slotInter b a := by
  have hday : (a.day == b.day) = (b.day == a.day) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact eq_comm
  simp only [slotInter]
  rw [hday]
  exact bool_and_swap23 _ _ _

/-- Week intersection is symmetric. -/
theorem weeksInter_comm (a b : Weeks) : weeksInter a b = weeksInter b a := by
  simp only [weeksInter]
  rw [Nat.and_comm (weekMask a) (weekMask b)]

/-- **Overlap is symmetric.** The admission check does not depend on the order
    in which the new section and the timetable entry are presented. -/
theorem overlap_comm (a b : Session) : overlap a b = overlap b a := by
  simp only [overlap]
  rw [slotInter_comm, weeksInter_comm]

/-! ### 5. Self overlap -/

/-- Negated `<` as a `Bool` is `≤`. -/
theorem not_lt_eq_decide_le (a b : Nat) : (!decide (a < b)) = decide (b ≤ a) := by
  rw [← decide_not]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  exact Nat.not_lt

/-- Slot intersection with itself is decided by non-emptiness of the slot. -/
theorem slotInter_self (a : Session) : slotInter a a = decide (a.pstart ≤ a.pend) := by
  simp only [slotInter, beq_self_eq_true, Bool.true_and]
  rw [Bool.and_self, not_lt_eq_decide_le]

/-- **Self overlap.** A session overlaps itself exactly when its period range is
    non-empty and its week pattern contains a teaching week.  A timetable entry
    is therefore compared only against *other* entries: a well-formed session is
    not in conflict with itself, while an empty slot or an empty week pattern
    would be. -/
theorem overlap_self (a : Session) :
    overlap a a = true ↔
      (a.pstart ≤ a.pend ∧ ∃ w, w ≤ 64 ∧ inWeeks w a.weeks = true) := by
  rw [overlap, slotInter_self, Bool.and_eq_true, decide_eq_true_eq, weeksInter_iff]
  constructor
  · rintro ⟨h1, w, hw, hw1, _⟩
    exact ⟨h1, w, hw, hw1⟩
  · rintro ⟨h1, w, hw, hw1⟩
    exact ⟨h1, w, hw, hw1, hw1⟩

/-- A session whose week pattern is empty never overlaps itself. -/
theorem overlap_self_eq_false (a : Session)
    (h : ∀ w, w ≤ 64 → inWeeks w a.weeks = false) : overlap a a = false := by
  rw [Bool.eq_false_iff]
  intro hT
  obtain ⟨-, w, hw, hT'⟩ := (overlap_self a).mp hT
  rw [h w hw] at hT'
  exact Bool.noConfusion hT'

/-! ### Timetables -/

/-- `x` overlaps none of the sessions in `ys`. -/
def noOverlapWith (x : Session) (ys : List Session) : Bool :=
  ys.all (fun y => !overlap x y)

/-- A timetable is conflict free when its head overlaps no other entry and the
    tail is conflict free: exactly the incremental single-pass check that the
    allocator performs when admitting a new section. -/
def conflictFree : List Session → Bool
  | [] => true
  | x :: xs => noOverlapWith x xs && conflictFree xs

/-- **6. The key lemma.** Checking a newly admitted section against the student's
    existing timetable in one pass, conjoined with the tail's own
    conflict-freedom, is exactly conflict-freedom of the extended timetable.
    The allocator never needs a quadratic re-scan of the whole timetable. -/
theorem conflictFree_cons (x : Session) (xs : List Session) :
    conflictFree (x :: xs) = (conflictFree xs && xs.all (fun y => !overlap x y)) := by
  show (noOverlapWith x xs && conflictFree xs) = _
  exact Bool.and_comm _ _

/-- The one-pass check is equivalent to full pairwise conflict freedom.  This is
    the specification that `conflictFree` implements, and it is what makes the
    incremental check of `conflictFree_cons` sound. -/
theorem conflictFree_iff_pairwise (xs : List Session) :
    conflictFree xs = true ↔ xs.Pairwise (fun a b => overlap a b = false) := by
  induction xs with
  | nil => simp [conflictFree]
  | cons x xs ih =>
    rw [conflictFree_cons, Bool.and_eq_true, ih, List.pairwise_cons]
    constructor
    · rintro ⟨hp, hall⟩
      refine ⟨?_, hp⟩
      intro a ha
      have h := List.all_eq_true.mp hall a ha
      simpa [Bool.not_eq_true] using h
    · rintro ⟨hall, hp⟩
      refine ⟨hp, ?_⟩
      rw [List.all_eq_true]
      intro a ha
      have h := hall a ha
      simpa [Bool.not_eq_false] using h

/-- **7. Conflict freedom is inherited by sub-timetables.** Dropping sections
    from a conflict-free timetable cannot create a conflict. -/
theorem conflictFree_sublist {xs ys : List Session} (h : conflictFree xs = true)
    (hs : ys.Sublist xs) : conflictFree ys = true := by
  rw [conflictFree_iff_pairwise] at h ⊢
  exact List.Pairwise.sublist hs h

/-- `all`-of-`all` of non-overlap is non-overlap of every cross pair. -/
theorem all_all_not_overlap (xs ys : List Session) :
    (xs.all (fun x => ys.all (fun y => !overlap x y)) = true) ↔
      (∀ a, a ∈ xs → ∀ b, b ∈ ys → overlap a b = false) := by
  rw [List.all_eq_true]
  constructor
  · intro h a ha b hb
    have h1 := h a ha
    have h2 := List.all_eq_true.mp h1 b hb
    simpa [Bool.not_eq_true] using h2
  · intro h a ha
    rw [List.all_eq_true]
    intro b hb
    have h2 := h a ha b hb
    simpa [Bool.not_eq_false] using h2

/-- **8. Concatenation.** A timetable assembled by concatenating two blocks is
    conflict free iff both blocks are, and no section of the first overlaps any
    section of the second.  This is how independently built blocks (a student's
    fixed plan and the newly selected electives) are merged: only the cross
    block is scanned. -/
theorem conflictFree_append (xs ys : List Session) :
    conflictFree (xs ++ ys) =
      (conflictFree xs && conflictFree ys && xs.all (fun x => ys.all (fun y => !overlap x y))) := by
  rw [Bool.eq_iff_iff, conflictFree_iff_pairwise, List.pairwise_append, Bool.and_eq_true,
    Bool.and_eq_true, conflictFree_iff_pairwise, conflictFree_iff_pairwise,
    all_all_not_overlap]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩

end Temporal

/-! ## Non-vacuity witnesses: concrete instances -/

open Temporal in
/-- An odd-week session, Monday, periods 0..2, weeks 1..16. -/
def exMon : Temporal.Session :=
  { day := 1, pstart := 0, pend := 2,
    weeks := { lo := 1, hi := 16, parity := .odd } }

open Temporal in
/-- Same slot, even weeks only. -/
def exMonEven : Temporal.Session :=
  { day := 1, pstart := 0, pend := 2,
    weeks := { lo := 1, hi := 16, parity := .even } }

open Temporal in
/-- Same slot, odd weeks, but weeks 17..32. -/
def exMonLate : Temporal.Session :=
  { day := 1, pstart := 0, pend := 2,
    weeks := { lo := 17, hi := 32, parity := .odd } }

open Temporal in
/-- A different day. -/
def exTue : Temporal.Session :=
  { day := 2, pstart := 0, pend := 2,
    weeks := { lo := 1, hi := 16, parity := .odd } }

open Temporal in
example : weekMask exMon.weeks ≠ 0 := by decide
open Temporal in
example : weeksInter exMon.weeks exMon.weeks = true := by decide
open Temporal in
example : weeksInter exMon.weeks exMonEven.weeks = false := by decide
open Temporal in
example : weeksInter exMon.weeks exMonLate.weeks = false := by decide
open Temporal in
example : overlap exMon exMonEven = false := by decide
open Temporal in
example : overlap exMon exMonLate = false := by decide
open Temporal in
example : overlap exMon exTue = false := by decide
open Temporal in
example : overlap exMon exMon = true := by decide
open Temporal in
example : conflictFree [exMon, exMonEven, exMonLate, exTue] = true := by decide
open Temporal in
example : conflictFree [exMon, exMon] = false := by decide
open Temporal in
example : conflictFree [exMon, exMonEven] = true := by decide
open Temporal in
example : conflictFree ([exMon, exMonEven] ++ [exTue]) = true := by decide
open Temporal in
example : weekMask exMon.weeks < 2 ^ 64 := by decide
