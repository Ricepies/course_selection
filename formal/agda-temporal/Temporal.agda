------------------------------------------------------------------------
--  Temporal conflict semantics for the flash-sale course-selection system.
--
--  A `Session` is one concrete meeting slot of a course (teacher, room and
--  course identity live elsewhere in the model; only *time* is modelled
--  here).  A student's tentative timetable is a `List Session`, and it is
--  admissible exactly when no two of its sessions collide.  This file
--  cross-checks, in Agda 2.8, the Boolean decision procedure that the
--  server's admission path executes while holding the seat lock.
--
--  No Agda standard library is installed in this environment, so all the
--  Bool/Nat/List/equality machinery is hand-rolled from Agda.Builtin.*.
--
--  NAMING NOTE: `overlap` is a reserved keyword in Agda 2.8 (it is the
--  cohesion modality, reserved unconditionally, even under --no-cohesion).
--  The Boolean checker is therefore spelled `overlapᵇ`; it is the same
--  function the specification calls `overlap`.
--
--  Checked with:  agda Temporal.agda
------------------------------------------------------------------------

module Temporal where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma

------------------------------------------------------------------------
-- 0. Propositional plumbing.
------------------------------------------------------------------------

data ⊥ : Set where

⊥-elim : {A : Set} → ⊥ → A
⊥-elim ()

¬_ : Set → Set
¬ A = A → ⊥

record ⊤ : Set where
  constructor tt

-- A canonical false proposition.  Every claim below concludes something
-- about a *computed* Boolean; a conclusion of the form `true ≡ true` would
-- hold no matter what the checkers do, so `False` is used to keep the
-- statements honest.
False : Set
False = 0 ≡ 1

False-elim : {A : Set} → False → A
False-elim ()

True≢False : ¬ (true ≡ false)
True≢False ()

False≢True : ¬ (false ≡ true)
False≢True ()

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl refl = refl

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl p = p

infixr 1 _⊎_

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

_×_ : (A B : Set) → Set
A × B = Σ A (λ _ → B)

infixr 2 _×_

------------------------------------------------------------------------
-- 1. Boolean connectives (the primitives carry none).
------------------------------------------------------------------------

_&&_ : Bool → Bool → Bool
false && _ = false
true  && b = b

_||_ : Bool → Bool → Bool
false || b = b
true  || _ = true

not : Bool → Bool
not false = true
not true  = false

not-invol : (b : Bool) → not (not b) ≡ b
not-invol false = refl
not-invol true  = refl

not-true→false : (b : Bool) → not b ≡ true → b ≡ false
not-true→false false e = refl
not-true→false true  ()

not-false→true : (b : Bool) → not b ≡ false → b ≡ true
not-false→true false ()
not-false→true true  e = refl

false→not-true : (b : Bool) → b ≡ false → not b ≡ true
false→not-true false e = refl
false→not-true true  ()

true→not-false : (b : Bool) → b ≡ true → not b ≡ false
true→not-false false ()
true→not-false true  e = refl

not-not-true : (b : Bool) → not (not b) ≡ true → b ≡ true
not-not-true true e = refl

not-not-false : (b : Bool) → not (not b) ≡ false → b ≡ false
not-not-false false e = refl

&&-true : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
&&-true false b e = ⊥-elim (False≢True e)
&&-true true  b e = refl , e

&&-intro : (a b : Bool) → a ≡ true → b ≡ true → (a && b) ≡ true
&&-intro false b ea eb = ⊥-elim (False≢True ea)
&&-intro true  b ea eb = eb

&&-comm : (a b : Bool) → (a && b) ≡ (b && a)
&&-comm false false = refl
&&-comm false true  = refl
&&-comm true  false = refl
&&-comm true  true  = refl

||-comm : (a b : Bool) → (a || b) ≡ (b || a)
||-comm false false = refl
||-comm false true  = refl
||-comm true  false = refl
||-comm true  true  = refl

||-assoc : (a b c : Bool) → ((a || b) || c) ≡ (a || (b || c))
||-assoc false b c = refl
||-assoc true  b c = refl

||-true-l : (a b : Bool) → a ≡ true → (a || b) ≡ true
||-true-l false b ()
||-true-l true  b e = refl

||-true-r : (a b : Bool) → b ≡ true → (a || b) ≡ true
||-true-r false b e = e
||-true-r true  b e = refl

------------------------------------------------------------------------
-- 2. Arithmetic the primitives do not supply.
------------------------------------------------------------------------

_<=_ : Nat → Nat → Bool
zero  <= m     = true
suc n <= zero  = false
suc n <= suc m = n <= m

infix 4 _<=_

-- The inductive (propositional) order on Nat, used by the specification.
data _≤_ : Nat → Nat → Set where
  z≤n : {n : Nat} → zero ≤ n
  s≤s : {m n : Nat} → m ≤ n → suc m ≤ suc n

infix 4 _≤_

<=-sound : (a b : Nat) → (a <= b) ≡ true → a ≤ b
<=-sound zero    b     e = z≤n
<=-sound (suc a) zero  ()
<=-sound (suc a) (suc b) e = s≤s (<=-sound a b e)

<=-complete : (a b : Nat) → a ≤ b → (a <= b) ≡ true
<=-complete zero    b     p    = refl
<=-complete (suc a) zero  ()
<=-complete (suc a) (suc b) (s≤s p) = <=-complete a b p

==-sound : (a b : Nat) → (a == b) ≡ true → a ≡ b
==-sound zero    zero    e    = refl
==-sound zero    (suc b) ()
==-sound (suc a) zero    ()
==-sound (suc a) (suc b) e    = cong suc (==-sound a b e)

==-complete : (a b : Nat) → a ≡ b → (a == b) ≡ true
==-complete zero    zero    refl = refl
==-complete (suc a) (suc b) refl = ==-complete a b refl

==-comm : (a b : Nat) → (a == b) ≡ (b == a)
==-comm zero    zero    = refl
==-comm zero    (suc b) = refl
==-comm (suc a) zero    = refl
==-comm (suc a) (suc b) = ==-comm a b

-- [n, n-1, ..., 0]; as a set of weeks this is exactly {0 .. n}.
downFrom : Nat → List Nat
downFrom zero    = zero ∷ []
downFrom (suc n) = suc n ∷ downFrom n

data _∈_ {A : Set} (x : A) : List A → Set where
  here  : {xs : List A} → x ∈ x ∷ xs
  there : {y : A} {ys : List A} → x ∈ ys → x ∈ y ∷ ys

infix 4 _∈_

zero∈downFrom : (n : Nat) → zero ∈ downFrom n
zero∈downFrom zero    = here
zero∈downFrom (suc n) = there (zero∈downFrom n)

-- Membership in the descending enumeration is closed under successor (one
-- step of the enumeration is exactly one successor).
downFrom-suc : (w n : Nat) → w ∈ downFrom n → suc w ∈ downFrom (suc n)
downFrom-suc w zero    here       = here
downFrom-suc w zero    (there ())
downFrom-suc w (suc n) here       = here
downFrom-suc w (suc n) (there m)  = there (downFrom-suc w n m)

-- Every week up to `n` is enumerated: this is the exhaustiveness argument
-- that makes the week scan complete.
≤→∈downFrom : (w n : Nat) → w ≤ n → w ∈ downFrom n
≤→∈downFrom zero    n     z≤n       = zero∈downFrom n
≤→∈downFrom (suc w) zero  ()
≤→∈downFrom (suc w) (suc n) (s≤s p) = downFrom-suc w n (≤→∈downFrom w n p)

------------------------------------------------------------------------
-- 3. Lists: membership, append, all, any.
------------------------------------------------------------------------

_++_ : {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

infixr 5 _++_

∈-++-l : {A : Set} {x : A} (xs ys : List A) → x ∈ xs → x ∈ xs ++ ys
∈-++-l []       ys ()
∈-++-l (z ∷ xs) ys here      = here
∈-++-l (z ∷ xs) ys (there m) = there (∈-++-l xs ys m)

∈-++-r : {A : Set} {x : A} (xs ys : List A) → x ∈ ys → x ∈ xs ++ ys
∈-++-r []       ys m = m
∈-++-r (z ∷ xs) ys m = there (∈-++-r xs ys m)

all : {A : Set} → (A → Bool) → List A → Bool
all p []       = true
all p (x ∷ xs) = p x && all p xs

any : {A : Set} → (A → Bool) → List A → Bool
any p []       = false
any p (x ∷ xs) = p x || any p xs

all-true : {A : Set} (p : A → Bool) (xs : List A) → all p xs ≡ true
         → (x : A) → x ∈ xs → p x ≡ true
all-true p []       e x ()
all-true p (y ∷ ys) e x here      = fst (&&-true (p y) (all p ys) e)
all-true p (y ∷ ys) e x (there m) =
  all-true p ys (snd (&&-true (p y) (all p ys) e)) x m

all-intro : {A : Set} (p : A → Bool) (xs : List A)
          → ((x : A) → x ∈ xs → p x ≡ true) → all p xs ≡ true
all-intro p []       h = refl
all-intro p (x ∷ xs) h =
  &&-intro (p x) (all p xs) (h x here) (all-intro p xs (λ y m → h y (there m)))

all-mono : {A : Set} (p q : A → Bool) (xs : List A)
         → ((x : A) → p x ≡ true → q x ≡ true)
         → all p xs ≡ true → all q xs ≡ true
all-mono p q []       h e = refl
all-mono p q (x ∷ xs) h e =
  &&-intro (q x) (all q xs)
           (h x (fst (&&-true (p x) (all p xs) e)))
           (all-mono p q xs h (snd (&&-true (p x) (all p xs) e)))

||-true : (a b : Bool) → (a || b) ≡ true → (a ≡ true) ⊎ (b ≡ true)
||-true false b e = inj₂ e
||-true true  b e = inj₁ refl

any-sound : {A : Set} (p : A → Bool) (xs : List A) → any p xs ≡ true
          → Σ A (λ x → (x ∈ xs) × (p x ≡ true))
any-sound p []       ()
any-sound p (x ∷ xs) e with ||-true (p x) (any p xs) e
... | inj₁ px = x , here , px
... | inj₂ a  = let (y , m , pe) = any-sound p xs a in y , there m , pe

any-complete : {A : Set} (p : A → Bool) (xs : List A) (x : A)
             → x ∈ xs → p x ≡ true → any p xs ≡ true
any-complete p (x ∷ xs) y here      e = ||-true-l (p x) (any p xs) e
any-complete p (x ∷ xs) y (there m) e =
  ||-true-r (p x) (any p xs) (any-complete p xs y m e)

any-ext : {A : Set} (p q : A → Bool) (xs : List A)
        → ((x : A) → p x ≡ q x) → any p xs ≡ any q xs
any-ext p q []       h = refl
any-ext p q (x ∷ xs) h =
  trans (cong (λ z → z || any p xs) (h x))
        (cong (λ z → q x || z) (any-ext p q xs h))

any-++ : {A : Set} (p : A → Bool) (xs ys : List A)
       → any p (xs ++ ys) ≡ (any p xs || any p ys)
any-++ p []       ys = refl
any-++ p (x ∷ xs) ys =
  trans (cong (λ z → p x || z) (any-++ p xs ys))
        (sym (||-assoc (p x) (any p xs) (any p ys)))

------------------------------------------------------------------------
-- 4. The temporal model.
------------------------------------------------------------------------

-- Week parity of a course's teaching schedule.
data Parity : Set where
  odd  : Parity
  even : Parity
  both : Parity

-- The closed week window [lo, hi], filtered by parity.
record Weeks : Set where
  constructor mkWeeks
  field
    lo     : Nat
    hi     : Nat
    parity : Parity

-- Teaching-period window [pstart, pend] on a given weekday, plus weeks.
record Session : Set where
  constructor mkSession
  field
    day    : Nat
    pstart : Nat
    pend   : Nat
    weeks  : Weeks

open Weeks
open Session

isOdd : Nat → Bool
isOdd zero    = false
isOdd (suc n) = not (isOdd n)

-- Specification-side parity: the inductive reading of "n is odd".
data IsOdd : Nat → Set where
  is-odd-1  : IsOdd (suc zero)
  is-odd-ss : {n : Nat} → IsOdd n → IsOdd (suc (suc n))

ParityOK : Parity → Nat → Set
ParityOK odd  w = IsOdd w
ParityOK even w = ¬ (IsOdd w)
ParityOK both w = ⊤

parityOK : Parity → Nat → Bool
parityOK odd  w = isOdd w
parityOK even w = not (isOdd w)
parityOK both w = true

-- The checker for odd and the specification agree, both ways.
isOdd-sound : (n : Nat) → isOdd n ≡ true → IsOdd n
isOdd-sound zero    ()
isOdd-sound (suc zero)    e = is-odd-1
isOdd-sound (suc (suc n)) e = is-odd-ss (isOdd-sound n (not-not-true (isOdd n) e))

isOdd-refute : (n : Nat) → isOdd n ≡ false → ¬ (IsOdd n)
isOdd-refute zero    e    ()
isOdd-refute (suc zero)    e    is-odd-1 = True≢False e
isOdd-refute (suc (suc n)) e (is-odd-ss h) =
  isOdd-refute n (not-not-false (isOdd n) e) h

isOdd-complete : (n : Nat) → IsOdd n → isOdd n ≡ true
isOdd-complete (suc zero)    is-odd-1      = refl
isOdd-complete (suc (suc n)) (is-odd-ss h) =
  trans (cong (λ z → not (not z)) (isOdd-complete n h)) refl

isOdd-refute' : (n : Nat) → ¬ (IsOdd n) → isOdd n ≡ false
isOdd-refute' zero    h = refl
isOdd-refute' (suc zero) h = ⊥-elim (h is-odd-1)
isOdd-refute' (suc (suc n)) h =
  trans (cong (λ z → not (not z)) (isOdd-refute' n (λ hn → h (is-odd-ss hn)))) refl

parityOK-sound : (p : Parity) (w : Nat) → parityOK p w ≡ true → ParityOK p w
parityOK-sound odd  w e = isOdd-sound w e
parityOK-sound even w e = isOdd-refute w (not-true→false (isOdd w) e)
parityOK-sound both w e = tt

parityOK-complete : (p : Parity) (w : Nat) → ParityOK p w → parityOK p w ≡ true
parityOK-complete odd  w h = isOdd-complete w h
parityOK-complete even w h = false→not-true (isOdd w) (isOdd-refute' w h)
parityOK-complete both w h = refl

-- Specification of "week w is taught by the course with schedule r".
record InWeeks (w : Nat) (r : Weeks) : Set where
  field
    lower : lo r ≤ w
    upper : w ≤ hi r
    par   : ParityOK (parity r) w

-- Week `w` is inside the window and matches its parity.
inWeeks : Nat → Weeks → Bool
inWeeks w r = (lo r <= w) && ((w <= hi r) && parityOK (parity r) w)

inWeeks-sound : (w : Nat) (r : Weeks) → inWeeks w r ≡ true → InWeeks w r
inWeeks-sound w r e with &&-true (lo r <= w) ((w <= hi r) && parityOK (parity r) w) e
... | lo-ok , rest with &&-true (w <= hi r) (parityOK (parity r) w) rest
...   | hi-ok , par-ok =
        record { lower = <=-sound (lo r) w lo-ok
               ; upper = <=-sound w (hi r) hi-ok
               ; par   = parityOK-sound (parity r) w par-ok }

inWeeks-complete : (w : Nat) (r : Weeks) → InWeeks w r → inWeeks w r ≡ true
inWeeks-complete w r iw =
  &&-intro (lo r <= w) ((w <= hi r) && parityOK (parity r) w)
    (<=-complete (lo r) w (InWeeks.lower iw))
    (&&-intro (w <= hi r) (parityOK (parity r) w)
       (<=-complete w (hi r) (InWeeks.upper iw))
       (parityOK-complete (parity r) w (InWeeks.par iw)))

-- The two closed period windows intersect.
periodsOverlap : Nat → Nat → Nat → Nat → Bool
periodsOverlap s₁ e₁ s₂ e₂ = (s₁ <= e₂) && (s₂ <= e₁)

-- Do the two week windows share a parity-compatible week?  We scan every
-- week of either window; `inWeeks w r` is false for `w` outside
-- [lo r, hi r], so the scan is exhaustive (see weeksOverlap-complete).
weeksOverlap : Weeks → Weeks → Bool
weeksOverlap r s =
  any (λ w → inWeeks w r && inWeeks w s)
      (downFrom (hi r) ++ downFrom (hi s))

weeksOverlap-sound : (r s : Weeks) → weeksOverlap r s ≡ true
                   → Σ Nat (λ w → InWeeks w r × InWeeks w s)
weeksOverlap-sound r s e with any-sound (λ w → inWeeks w r && inWeeks w s)
                                     (downFrom (hi r) ++ downFrom (hi s)) e
... | (w , _ , pw) =
      w , ( inWeeks-sound w r (fst (&&-true (inWeeks w r) (inWeeks w s) pw))
          , inWeeks-sound w s (snd (&&-true (inWeeks w r) (inWeeks w s) pw)) )

weeksOverlap-complete : (r s : Weeks)
                      → Σ Nat (λ w → InWeeks w r × InWeeks w s)
                      → weeksOverlap r s ≡ true
weeksOverlap-complete r s (w , iwr , iws) =
  any-complete (λ v → inWeeks v r && inWeeks v s)
    (downFrom (hi r) ++ downFrom (hi s)) w
    (∈-++-l (downFrom (hi r)) (downFrom (hi s))
            (≤→∈downFrom w (hi r) (InWeeks.upper iwr)))
    (&&-intro (inWeeks w r) (inWeeks w s)
              (inWeeks-complete w r iwr) (inWeeks-complete w s iws))

and3 : Bool → Bool → Bool → Bool
and3 a b c = a && (b && c)

-- Two sessions collide when they meet on the same day, their period
-- windows intersect, and their week windows share a parity-compatible week.
overlapᵇ : Session → Session → Bool
overlapᵇ a b =
  and3 (day a == day b)
       (periodsOverlap (pstart a) (pend a) (pstart b) (pend b))
       (weeksOverlap (weeks a) (weeks b))

-- All ordered pairs of *distinct positions*, compared with `p`.
allPairs : {A : Set} → (A → A → Bool) → List A → Bool
allPairs p []       = true
allPairs p (x ∷ xs) = all (p x) xs && allPairs p xs

not-overlapᵇ : Session → Session → Bool
not-overlapᵇ a b = not (overlapᵇ a b)

-- A timetable is admissible when no two of its sessions collide.
conflictFree : List Session → Bool
conflictFree = allPairs not-overlapᵇ

------------------------------------------------------------------------
-- 5. THEOREM 1: overlap is symmetric.
--
-- Needed by the allocator: the seat lock compares a *candidate* session
-- against the stored ones, and the answer must not depend on which side of
-- the comparison the candidate lands on.
------------------------------------------------------------------------

and3-cong : (a a' b b' c c' : Bool) → a ≡ a' → b ≡ b' → c ≡ c'
          → and3 a b c ≡ and3 a' b' c'
and3-cong a a' b b' c c' ea eb ec =
  trans (cong (λ z → z && (b && c)) ea)
        (cong (λ z → a' && z)
              (trans (cong (λ z → z && c) eb)
                     (cong (λ z → b' && z) ec)))

weeksOverlap-comm : (r s : Weeks) → weeksOverlap r s ≡ weeksOverlap s r
weeksOverlap-comm r s = goal
  where
    A = downFrom (hi r)
    B = downFrom (hi s)
    p : Nat → Bool
    p w = inWeeks w r && inWeeks w s
    q : Nat → Bool
    q w = inWeeks w s && inWeeks w r
    pq : (w : Nat) → p w ≡ q w
    pq w = &&-comm (inWeeks w r) (inWeeks w s)
    goal : any p (A ++ B) ≡ any q (B ++ A)
    goal =
      trans (any-++ p A B)
        (trans (cong (λ z → z || any p B) (any-ext p q A pq))
          (trans (cong (λ z → any q A || z) (any-ext p q B pq))
            (trans (||-comm (any q A) (any q B))
                   (sym (any-++ q B A)))))

periodsOverlap-comm : (s₁ e₁ s₂ e₂ : Nat)
                    → periodsOverlap s₁ e₁ s₂ e₂ ≡ periodsOverlap s₂ e₂ s₁ e₁
periodsOverlap-comm s₁ e₁ s₂ e₂ = &&-comm (s₁ <= e₂) (s₂ <= e₁)

overlapᵇ-comm : (a b : Session) → overlapᵇ a b ≡ overlapᵇ b a
overlapᵇ-comm a b =
  and3-cong (day a == day b) (day b == day a)
            (periodsOverlap (pstart a) (pend a) (pstart b) (pend b))
            (periodsOverlap (pstart b) (pend b) (pstart a) (pend a))
            (weeksOverlap (weeks a) (weeks b))
            (weeksOverlap (weeks b) (weeks a))
            (==-comm (day a) (day b))
            (periodsOverlap-comm (pstart a) (pend a) (pstart b) (pend b))
            (weeksOverlap-comm (weeks a) (weeks b))

------------------------------------------------------------------------
-- 6. THEOREM 2: the cons-characterisation used by the admission path.
--
-- `conflictFree` is defined through `allPairs`, which compares each element
-- with the *rest* of the list; the theorem says this is the same as "the
-- tail is conflict free and the new element collides with nothing in the
-- tail".  The two sides differ by an `&&` swap, so this is not `refl` and
-- the unfolding really is a theorem about the checker.
------------------------------------------------------------------------

conflictFree-cons : (x : Session) (xs : List Session)
                  → conflictFree (x ∷ xs)
                    ≡ (conflictFree xs && all (not-overlapᵇ x) xs)
conflictFree-cons x xs = &&-comm (all (not-overlapᵇ x) xs) (allPairs not-overlapᵇ xs)

-- The exact predicate evaluated under the seat lock: prepending a session
-- that collides with nothing already present preserves admissibility.
conflictFree-prepend : (x : Session) (xs : List Session)
                     → conflictFree xs ≡ true
                     → all (not-overlapᵇ x) xs ≡ true
                     → conflictFree (x ∷ xs) ≡ true
conflictFree-prepend x xs ex ea =
  trans (conflictFree-cons x xs)
        (&&-intro (conflictFree xs) (all (not-overlapᵇ x) xs) ex ea)

------------------------------------------------------------------------
-- 7. THEOREM 3: monotonicity under sublist inclusion.
--
-- "xs is a sublist of ys" is *positional*: it preserves multiplicity.  This
-- is the correct hypothesis, and it is not a technicality -- section 10
-- refutes the pointwise (set-like) version with a concrete counterexample.
-- Operationally it says the server must store a list of sessions per
-- student, not a set: a duplicated session collides with itself.
------------------------------------------------------------------------

data SubList {A : Set} : List A → List A → Set where
  sub-[]   : {ys : List A} → SubList [] ys
  sub-skip : {x : A} {xs ys : List A} → SubList xs ys → SubList xs (x ∷ ys)
  sub-keep : {x : A} {xs ys : List A} → SubList xs ys → SubList (x ∷ xs) (x ∷ ys)

all-sub : {A : Set} (p : A → Bool) {xs ys : List A}
        → all p ys ≡ true → SubList xs ys → all p xs ≡ true
all-sub p {[]}     e s = refl
all-sub p {x ∷ xs} {[]}     e ()
all-sub p {x ∷ xs} {y ∷ ys} e (sub-skip s) =
  all-sub p (snd (&&-true (p y) (all p ys) e)) s
all-sub p {x ∷ xs} {y ∷ ys} e (sub-keep s) =
  &&-intro (p y) (all p xs)
           (fst (&&-true (p y) (all p ys) e))
           (all-sub p (snd (&&-true (p y) (all p ys) e)) s)

conflictFree-sublist : (xs ys : List Session)
                     → SubList xs ys
                     → conflictFree ys ≡ true
                     → conflictFree xs ≡ true
conflictFree-sublist []       ys s e = refl
conflictFree-sublist (x ∷ xs) [] () e
conflictFree-sublist (x ∷ xs) (y ∷ ys) (sub-skip s) e =
  conflictFree-sublist (x ∷ xs) ys s
    (snd (&&-true (all (not-overlapᵇ y) ys) (allPairs not-overlapᵇ ys) e))
conflictFree-sublist (x ∷ xs) (y ∷ ys) (sub-keep s) e =
  &&-intro (all (not-overlapᵇ y) xs) (allPairs not-overlapᵇ xs)
           (all-sub (not-overlapᵇ y)
                    (fst (&&-true (all (not-overlapᵇ y) ys) (allPairs not-overlapᵇ ys) e))
                    s)
           (conflictFree-sublist xs ys s
                    (snd (&&-true (all (not-overlapᵇ y) ys) (allPairs not-overlapᵇ ys) e)))

------------------------------------------------------------------------
-- 8. THEOREM 4: decidability of the overlap relation.
--
-- Deciding `overlapᵇ a b ≡ true` by matching on a Bool would be vacuous, so
-- we first give an *independent* inductive specification `Overlaps` (order,
-- range and parity as inductive relations, not as the very same Bool
-- recursions), then prove the Boolean checker sound and complete for it.
-- `overlapᵇ-dec` is then a genuine decision procedure for `Overlaps`.
------------------------------------------------------------------------

record Overlaps (a b : Session) : Set where
  constructor mkOverlaps
  field
    sameDay : day a ≡ day b
    perAB   : pstart a ≤ pend b
    perBA   : pstart b ≤ pend a
    wk      : Σ Nat (λ w → InWeeks w (weeks a) × InWeeks w (weeks b))

-- The checker accepts only genuinely overlapping pairs.
overlapᵇ-sound : (a b : Session) → overlapᵇ a b ≡ true → Overlaps a b
overlapᵇ-sound a b e
  with &&-true (day a == day b)
               ((periodsOverlap (pstart a) (pend a) (pstart b) (pend b))
                && weeksOverlap (weeks a) (weeks b)) e
... | day-ok , rest
  with &&-true (periodsOverlap (pstart a) (pend a) (pstart b) (pend b))
               (weeksOverlap (weeks a) (weeks b)) rest
...   | per-ok , wk-ok
  with &&-true (pstart a <= pend b) (pstart b <= pend a) per-ok
...     | ab , ba =
          record { sameDay = ==-sound (day a) (day b) day-ok
                 ; perAB   = <=-sound (pstart a) (pend b) ab
                 ; perBA   = <=-sound (pstart b) (pend a) ba
                 ; wk      = weeksOverlap-sound (weeks a) (weeks b) wk-ok }

-- The checker accepts every genuinely overlapping pair.
overlapᵇ-complete : (a b : Session) → Overlaps a b → overlapᵇ a b ≡ true
overlapᵇ-complete a b ov =
  &&-intro (day a == day b)
           ((periodsOverlap (pstart a) (pend a) (pstart b) (pend b))
            && weeksOverlap (weeks a) (weeks b))
    (==-complete (day a) (day b) (Overlaps.sameDay ov))
    (&&-intro (periodsOverlap (pstart a) (pend a) (pstart b) (pend b))
              (weeksOverlap (weeks a) (weeks b))
       (&&-intro (pstart a <= pend b) (pstart b <= pend a)
                 (<=-complete (pstart a) (pend b) (Overlaps.perAB ov))
                 (<=-complete (pstart b) (pend a) (Overlaps.perBA ov)))
       (weeksOverlap-complete (weeks a) (weeks b) (Overlaps.wk ov)))

data Dec (P : Set) : Set where
  yes : P → Dec P
  no  : ¬ P → Dec P

-- Decidability, with the specification (not the checker) in the statement.
overlapᵇ-dec : (a b : Session) → Dec (Overlaps a b)
overlapᵇ-dec a b with overlapᵇ a b in eq
... | true  = yes (overlapᵇ-sound a b eq)
... | false = no (λ ov → False≢True (trans (sym eq) (overlapᵇ-complete a b ov)))

-- The same thing in the `⊎`-form, so the two branches are explicit.
overlapᵇ-decidable : (a b : Session) → Overlaps a b ⊎ ¬ (Overlaps a b)
overlapᵇ-decidable a b with overlapᵇ-dec a b
... | yes ov = inj₁ ov
... | no  h  = inj₂ h

------------------------------------------------------------------------
-- 9. Soundness and completeness of `conflictFree` against a positional
--    specification.
--
-- The specification `CF` is inductive and positional: a timetable is valid
-- when its tail is valid and its head overlaps no member of the tail.  This
-- is the honest reading of the allocator ("no two *distinct entries* of the
-- stored list collide"): a session stored twice is two entries and must be
-- rejected, which is exactly what `CF` says and what section 10 exploits.
--
-- Both directions matter operationally.  Soundness: no seat is granted on a
-- colliding timetable.  Completeness: no valid timetable is spuriously
-- rejected, which under a flash-sale rule is an unrecoverable lost seat.
------------------------------------------------------------------------

data CF : List Session → Set where
  cf-[]   : CF []
  cf-cons : {x : Session} {xs : List Session}
          → CF xs
          → ((y : Session) → y ∈ xs → ¬ (Overlaps x y))
          → CF (x ∷ xs)

-- The checker and the specification agree, both ways.
overlapᵇ-false : (a b : Session) → ¬ (Overlaps a b) → overlapᵇ a b ≡ false
overlapᵇ-false a b h with overlapᵇ a b in eq
... | true  = ⊥-elim (h (overlapᵇ-sound a b eq))
... | false = refl

conflictFree-sound : (xs : List Session) → conflictFree xs ≡ true → CF xs
conflictFree-sound []       e = cf-[]
conflictFree-sound (x ∷ xs) e
  with &&-true (all (not-overlapᵇ x) xs) (allPairs not-overlapᵇ xs) e
... | a , b =
      cf-cons (conflictFree-sound xs b)
              (λ y m ov →
                 False≢True
                   (trans (sym (not-true→false (overlapᵇ x y)
                                 (all-true (not-overlapᵇ x) xs a y m)))
                          (overlapᵇ-complete x y ov)))

conflictFree-complete : (xs : List Session) → CF xs → conflictFree xs ≡ true
conflictFree-complete []       cf-[] = refl
conflictFree-complete (x ∷ xs) (cf-cons c h) =
  &&-intro (all (not-overlapᵇ x) xs) (allPairs not-overlapᵇ xs)
    (all-intro (not-overlapᵇ x) xs
       (λ y m → trans (cong not (overlapᵇ-false x y (h y m))) refl))
    (conflictFree-complete xs c)

-- Overlap is symmetric as a relation, not just as a checker (Theorem 1 is
-- used here).  Needed because `CF` compares head-against-tail, so a pair
-- reached from the "wrong" side has to be flipped.
Overlaps-comm : (a b : Session) → Overlaps a b → Overlaps b a
Overlaps-comm a b ov =
  overlapᵇ-sound b a (trans (sym (overlapᵇ-comm a b)) (overlapᵇ-complete a b ov))

-- A valid timetable admits only *identical* overlapping members: if two
-- stored sessions collide, they are the same session listed twice, which
-- `CF` forbids unless they are literally the same entry.  This is the
-- statement the allocator relies on when it answers "may this seat be
-- granted?" by looking only at the candidate's own conflicts.
CF-overlap-eq : (xs : List Session) → CF xs
              → (x y : Session) → x ∈ xs → y ∈ xs
              → Overlaps x y → x ≡ y
CF-overlap-eq (z ∷ zs) (cf-cons c h) x y x∈ y∈ ov with x∈ | y∈
... | here  | here  = refl
... | here  | there m = ⊥-elim (h y m ov)
... | there m | here = ⊥-elim (h x m (Overlaps-comm x y ov))
... | there m | there n = CF-overlap-eq zs c x y m n ov

conflictFree-no-overlap : (xs : List Session) → conflictFree xs ≡ true
                        → (x y : Session) → x ∈ xs → y ∈ xs
                        → Overlaps x y → x ≡ y
conflictFree-no-overlap xs e = CF-overlap-eq xs (conflictFree-sound xs e)

------------------------------------------------------------------------
-- 10. Why the monotonicity hypothesis must be positional.
--
-- Pointwise ("every session of xs occurs somewhere in ys") inclusion does
-- not suffice: a duplicated session is admitted by the set of sessions but
-- collides with itself in the list.  The counterexample below is computed,
-- not assumed: the single-session timetable is accepted and the duplicated
-- one is rejected.
------------------------------------------------------------------------

selfSession : Session
selfSession = mkSession 0 0 0 (mkWeeks 0 0 both)

selfSession-overlaps : overlapᵇ selfSession selfSession ≡ true
selfSession-overlaps = refl

cf-one : conflictFree (selfSession ∷ []) ≡ true
cf-one = refl

cf-two : conflictFree (selfSession ∷ selfSession ∷ []) ≡ false
cf-two = refl

pointwise-⊆ : List Session → List Session → Set
pointwise-⊆ xs ys = (s : Session) → s ∈ xs → s ∈ ys

pointwise-insufficient :
    pointwise-⊆ (selfSession ∷ selfSession ∷ []) (selfSession ∷ [])
  × (conflictFree (selfSession ∷ []) ≡ true)
  × (conflictFree (selfSession ∷ selfSession ∷ []) ≡ false)
pointwise-insufficient = ins , cf-one , cf-two
  where
    ins : pointwise-⊆ (selfSession ∷ selfSession ∷ []) (selfSession ∷ [])
    ins s here                = here
    ins s (there here)        = here
    ins s (there (there ()))

------------------------------------------------------------------------
-- 11. The checkers on concrete sessions, evaluated by the type checker.
--
-- These are the regression cases for the allocator's hot path.  They pin
-- down the parity handling (odd / even windows really do or do not meet)
-- and the day / period tests.  All are closed `refl` checks, i.e. Agda
-- normalises the recursion and confirms the value.
------------------------------------------------------------------------

-- Mon periods 1-2, odd weeks 1..5.
sA : Session
sA = mkSession 1 1 2 (mkWeeks 1 5 odd)

-- Mon periods 2-3, odd weeks 3..9.  Shares period 2 and odd weeks 3, 5.
sB : Session
sB = mkSession 1 2 3 (mkWeeks 3 9 odd)

-- Same slot as sA but on Tuesday.
sC : Session
sC = mkSession 2 1 2 (mkWeeks 1 5 odd)

-- Same slot as sA but on even weeks 2..4: never meets sA.
sD : Session
sD = mkSession 1 1 2 (mkWeeks 2 4 even)

-- Even weeks 2..8, periods 2-3 on Monday: meets sD, not sA.
sE : Session
sE = mkSession 1 2 3 (mkWeeks 2 8 even)

ex1 : overlapᵇ sA sB ≡ true
ex1 = refl

ex2 : overlapᵇ sA sC ≡ false
ex2 = refl

ex3 : overlapᵇ sA sD ≡ false
ex3 = refl

ex4 : overlapᵇ sD sE ≡ true
ex4 = refl

ex5 : overlapᵇ sA sE ≡ false
ex5 = refl

-- A genuinely admissible three-session timetable.
ex6 : conflictFree (sA ∷ sC ∷ sD ∷ []) ≡ true
ex6 = refl

-- Adding sB to sA is rejected: they share Monday period 2 and odd weeks.
ex7 : conflictFree (sA ∷ sB ∷ []) ≡ false
ex7 = refl

-- The decidability procedure really computes: it returns `yes` here.
ex8 : Dec (Overlaps sA sB)
ex8 = overlapᵇ-dec sA sB

ex9 : Dec (Overlaps sA sD)
ex9 = overlapᵇ-dec sA sD
