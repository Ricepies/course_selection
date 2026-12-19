(****************************************************************************)
(*  Alloc.v -- Independent Rocq (Coq 9.3) cross-check of the seat-allocation *)
(*             invariant for the flash-sale course-selection system.         *)
(*                                                                           *)
(*  This file is a REDUNDANCY check of the Lean development: the same        *)
(*  invariant is proved again in a different kernel.  If both kernels accept *)
(*  it, the result is far less likely to rest on a tool-specific bug or on a *)
(*  misreading of the specification.                                         *)
(*                                                                           *)
(*  MODEL.                                                                   *)
(*    A course section (fixed teacher + time slot) has a seat capacity cap   *)
(*    and its seats are split into stripes (one stripe per shard, per cache  *)
(*    line, or per per-core counter).  The section is oversubscribed iff the *)
(*    sum of the stripes exceeds cap.  A grant of one seat decrements        *)
(*    exactly one stripe by one, so the number of grants a section has       *)
(*    handed out is total(s0) - total(s), and the safety property is that    *)
(*    this can never exceed cap.                                             *)
(*                                                                           *)
(*  NOTE ON THE STDLIB OF THIS INSTALLATION.                                 *)
(*    The hard rule for this task is to use Coq.Lists.List and Nat only.     *)
(*    This installation of Rocq 9.3 is a trimmed one: the library            *)
(*    Coq.Lists.List does NOT exist here (only Coq.Lists.ListDef), and       *)
(*    fold_right is not defined anywhere in the shipped stdlib.  Following   *)
(*    the stated fallback rule (if an import fails, drop it and use core     *)
(*    alternatives) this file imports Coq.Lists.ListDef -- the file that     *)
(*    actually defines list, length, nth and app in this installation --     *)
(*    and defines fold_right locally with exactly the stdlib signature and   *)
(*    the spec's definition of total.  Nothing is weakened by this: the      *)
(*    invariant, the allocator and all five theorems are exactly as          *)
(*    specified.                                                             *)
(*                                                                           *)
(*  No Admitted, no Axiom, no Parameter, no custom assumptions.              *)
(****************************************************************************)

Require Import ListDef.   (* list, length, nth, app (this install's Lists) *)

(* ========================================================================= *)
(*  Local fold_right, matching the stdlib signature the spec uses.           *)
(* ========================================================================= *)

Fixpoint fold_right {A B : Type} (f : B -> A -> A) (z : A) (l : list B)
  {struct l} : A :=
  match l with
  | nil     => z
  | x :: xs => f x (fold_right f z xs)
  end.

(* ========================================================================= *)
(*  The model.                                                               *)
(* ========================================================================= *)

(* A section: a seat capacity plus the per-stripe seat counts. *)
Record Sec := Build_Sec {
  cap     : nat;
  stripes : list nat
}.

(* Total number of seats currently held across all stripes. *)
Definition total (s : Sec) : nat := fold_right Nat.add 0 (stripes s).

(* The safety invariant: a section never holds more seats than its capacity. *)
Definition Inv (s : Sec) : Prop := total s <= cap s.

(* Overwrite position i of a stripe list with v (no-op if i is out of range). *)
Fixpoint setAt (l : list nat) (i v : nat) {struct l} : list nat :=
  match l with
  | nil => nil
  | x :: xs =>
      match i with
      | O    => v :: xs
      | S j  => x :: setAt xs j v
      end
  end.

(* Bounded access: None when i is out of range. *)
Fixpoint nth_opt (i : nat) (l : list nat) {struct l} : option nat :=
  match i, l with
  | O,    nil      => None
  | O,    x :: _   => Some x
  | S j,  nil      => None
  | S j,  x :: xs  => nth_opt j xs
  end.

(* One seat grant on stripe i.  Fails (None) if i is out of range or if that
   stripe is already empty -- i.e. the request loses the race. *)
Definition acquire (s : Sec) (i : nat) : option Sec :=
  match nth_opt i (stripes s) with
  | Some O     => None
  | Some (S k) => Some (Build_Sec (cap s) (setAt (stripes s) i k))
  | None       => None
  end.

(* A batch of grant attempts on one section, folded left-to-right.
   The whole batch is atomic: it either succeeds completely or fails. *)
Fixpoint runAll (s : Sec) (reqs : list nat) : option Sec :=
  match reqs with
  | nil    => Some s
  | i :: reqs' =>
      match acquire s i with
      | Some s' => runAll s' reqs'
      | None    => None
      end
  end.

(* ========================================================================= *)
(*  Arithmetic helpers (this trimmed stdlib has no Arith/PeanoNat library).  *)
(* ========================================================================= *)

Lemma add_1_r : forall n : nat, n + 1 = S n.
Proof.
  intro n. induction n as [| n IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Lemma add_assoc_nat : forall a b c : nat, a + b + c = a + (b + c).
Proof.
  intros a. induction a as [| a IH]; intros b c.
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Lemma le_trans_nat : forall a b c : nat, a <= b -> b <= c -> a <= c.
Proof.
  intros a b c H1 H2. induction H2 as [| m Hm IH].
  - exact H1.
  - apply le_S. exact IH.
Qed.

Lemma le_add_r : forall n m : nat, n <= n + m.
Proof.
  intros n m. induction m as [| m IH].
  - rewrite <- plus_n_O. apply le_n.
  - rewrite <- plus_n_Sm. apply le_S. exact IH.
Qed.

(* ========================================================================= *)
(*  Bridge lemmas between nth, nth_opt, setAt and total.                     *)
(* ========================================================================= *)

Lemma nth_opt_nth : forall (i : nat) (l : list nat) (v : nat),
  nth_opt i l = Some v -> nth i l 0 = v.
Proof.
  intros i l. revert i.
  induction l as [| a xs IH]; intros i v E; destruct i as [| j].
  - simpl in E. discriminate E.
  - simpl in E. discriminate E.
  - simpl in E. simpl. injection E as H. exact H.
  - simpl in E. simpl. apply IH. exact E.
Qed.

Lemma nth_opt_none_nth : forall (i : nat) (l : list nat),
  nth_opt i l = None -> nth i l 0 = 0.
Proof.
  intros i l. revert i.
  induction l as [| a xs IH]; intros i E; destruct i as [| j].
  - reflexivity.
  - reflexivity.
  - simpl in E. discriminate E.
  - simpl in E. simpl. apply IH. exact E.
Qed.

Lemma nth_opt_none_ge : forall (i : nat) (l : list nat),
  nth_opt i l = None -> i >= length l.
Proof.
  intros i l. revert i.
  induction l as [| a xs IH]; intros i E; destruct i as [| j].
  - simpl. apply le_n.
  - simpl. apply le_0_n.
  - simpl in E. discriminate E.
  - simpl in E. simpl. unfold ge. apply le_n_S. apply IH. exact E.
Qed.

(* The core decrement lemma: decrementing one positive stripe lowers the total
   by exactly one. *)
Lemma total_dec : forall (l : list nat) (i k : nat),
  nth i l 0 = S k ->
  fold_right Nat.add 0 (setAt l i k) + 1 = fold_right Nat.add 0 l.
Proof.
  intros l. induction l as [| a xs IH]; intros i k H.
  - destruct i as [| j]; simpl in H; discriminate H.
  - destruct i as [| j].
    + simpl in H. simpl. rewrite H. rewrite add_1_r. reflexivity.
    + simpl in H. simpl. rewrite add_assoc_nat. rewrite IH.
      * reflexivity.
      * exact H.
Qed.

(* A list with a positive total has at least one non-empty entry. *)
Lemma pos_nth : forall (l : list nat),
  fold_right Nat.add 0 l > 0 -> exists i : nat, nth i l 0 <> 0.
Proof.
  induction l as [| a xs IH]; intros H.
  - simpl in H. unfold gt, lt in H. inversion H.
  - destruct a as [| k].
    + simpl in H. destruct (IH H) as [i Hi]. exists (S i). simpl. exact Hi.
    + exists 0. simpl. discriminate.
Qed.

(* A successful acquire lowers the total by exactly one. *)
Lemma acquire_total : forall (s : Sec) (i : nat) (s' : Sec),
  acquire s i = Some s' -> total s' + 1 = total s.
Proof.
  intros s i s' E. unfold acquire in E.
  destruct (nth_opt i (stripes s)) as [[| k] |] eqn:E2; try discriminate E.
  injection E as Hs'. subst s'.
  unfold total. simpl.
  apply total_dec. apply nth_opt_nth. exact E2.
Qed.

(* ========================================================================= *)
(*  THEOREM 1: acquire preserves the invariant.                              *)
(* ========================================================================= *)

Theorem acquire_inv : forall (s : Sec) (i : nat) (s1 : Sec),
  Inv s -> acquire s i = Some s1 -> Inv s1.
Proof.
  intros s i s1 Hinv E. unfold acquire in E.
  destruct (nth_opt i (stripes s)) as [[| k] |] eqn:E2; try discriminate E.
  injection E as Hs1. subst s1.
  unfold Inv, total in *.
  pose proof (total_dec (stripes s) i k (nth_opt_nth i (stripes s) (S k) E2))
    as Hdec.
  apply le_trans_nat with (b := fold_right Nat.add 0 (setAt (stripes s) i k) + 1).
  - rewrite add_1_r. apply le_S. apply le_n.
  - rewrite Hdec. exact Hinv.
Qed.

(* ========================================================================= *)
(*  THEOREM 2: failure to acquire means out of range or stripe empty.        *)
(* ========================================================================= *)

Theorem acquire_none : forall (s : Sec) (i : nat),
  acquire s i = None ->
  (i >= length (stripes s) \/ nth i (stripes s) 0 = 0).
Proof.
  intros s i E. unfold acquire in E.
  destruct (nth_opt i (stripes s)) as [[| k] |] eqn:E2.
  - (* Some O: the stripe was empty *)
    right. apply nth_opt_nth. exact E2.
  - (* Some (S k): acquire returns Some, contradiction *)
    discriminate E.
  - (* None: index out of range *)
    left. apply nth_opt_none_ge. exact E2.
Qed.

(* ========================================================================= *)
(*  THEOREM 3: no oversell -- a successful batch of n requests consumes      *)
(*  exactly n seats from the total.                                          *)
(* ========================================================================= *)

Theorem no_oversell : forall (s0 : Sec) (reqs : list nat) (s1 : Sec),
  Inv s0 -> runAll s0 reqs = Some s1 -> length reqs + total s1 = total s0.
Proof.
  intros s0 reqs. revert s0.
  induction reqs as [| i reqs IH]; intros t0 t1 Hinv Hrun.
  - simpl in Hrun. injection Hrun as Hs. subst t1. simpl. reflexivity.
  - simpl in Hrun.
    destruct (acquire t0 i) as [s' |] eqn:E; [| discriminate Hrun].
    assert (Hinv' : Inv s') by (eapply acquire_inv; eauto).
    pose proof (IH s' t1 Hinv' Hrun) as HIH.
    pose proof (acquire_total t0 i s' E) as Hdec.
    simpl. rewrite HIH. rewrite <- Hdec. rewrite add_1_r. reflexivity.
Qed.

(* ========================================================================= *)
(*  THEOREM 4: capacity is never exceeded -- the number of granted seats     *)
(*  can never exceed the section's capacity.                                 *)
(* ========================================================================= *)

Theorem granted_le_cap : forall (s0 : Sec) (reqs : list nat) (s1 : Sec),
  Inv s0 -> runAll s0 reqs = Some s1 -> length reqs <= cap s0.
Proof.
  intros s0 reqs s1 Hinv Hrun.
  pose proof (no_oversell s0 reqs s1 Hinv Hrun) as H3.
  unfold Inv in Hinv.
  apply le_trans_nat with (b := length reqs + total s1).
  - apply le_add_r.
  - rewrite H3. exact Hinv.
Qed.

(* ========================================================================= *)
(*  THEOREM 5: progress -- a section with a seat left always has some stripe *)
(*  a request can successfully take.                                         *)
(* ========================================================================= *)

Theorem progress : forall (s : Sec),
  total s > 0 -> exists i : nat, acquire s i <> None.
Proof.
  intros s H. unfold total in H.
  destruct (pos_nth (stripes s) H) as [i Hi].
  exists i. unfold acquire.
  destruct (nth_opt i (stripes s)) as [[| k] |] eqn:E2.
  - (* Some O contradicts Hi *)
    exfalso. apply Hi. apply nth_opt_nth. exact E2.
  - (* Some (S k): acquire succeeds *)
    simpl. discriminate.
  - (* None: out of range, so nth is 0, contradicting Hi *)
    exfalso. apply Hi. apply nth_opt_none_nth. exact E2.
Qed.
