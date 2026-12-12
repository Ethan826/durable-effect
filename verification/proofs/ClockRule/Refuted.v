(* The clock rule (P-A): the refuted variants R1 to R7, kept with their counterexamples.

   From the dossier's section 3, "Refuted statements, kept". Each variant is written as a
   proposition next to the statement it varies, its counterexample is a concrete term, and
   a theorem proves the variant false on it. So the statements of Statements.v are not
   weaker than intended: the anchored rule is told apart from revision 5's rule and from
   the late-anchor rule, and each of H0, H1, H2 and H3 carries weight in C14. Every proof
   here is complete. This file does not import Statements.v. *)

From Coq Require Import ZArith QArith Qround List Bool Lia.
From ClockRule Require Import Defs NonVacuity.
Import ListNotations.
Open Scope Z_scope.

(* ---- The hypotheses of `timed`, one by one --------------------------------------------- *)

Definition hyp_H1 (rs : list row) (T : nat -> Q) (E : Q) : Prop :=
  forall i r, nth_error rs i = Some r -> (inject_Z (reading r) <= T i + E)%Q.

Definition hyp_H2 (T : nat -> Q) : Prop := forall i, (T i <= T (S i))%Q.

Definition hyp_H3 (rs : list row) (T : nat -> Q) (lead : Q) : Prop :=
  forall i r k, nth_error rs i = Some r -> credit r = Some k -> 0 < dur k ->
    (T (born k) + inject_Z (dur k) - lead <= T i)%Q.

(* `timed` is exactly H0 with these three, so dropping one below drops nothing else. *)
Lemma timed_split : forall rs T E lead,
  timed rs T E lead
  <-> (0 <= lead)%Q /\ hyp_H1 rs T E /\ hyp_H2 T /\ hyp_H3 rs T lead.
Proof.
  intros rs T E lead. split.
  - intros [h0 h1 h2 h3]. repeat split; assumption.
  - intros [h0 [h1 [h2 h3]]]. constructor; assumption.
Qed.

(* The conclusion of C14 at one row. *)
Definition within_count (rs : list row) (T : nat -> Q) (E lead : Q) (i : nat) (r : row)
  : Prop :=
  (inject_Z (after r) <= T i + E + lead * inject_Z (Z.of_nat (credits rs i)))%Q.

Ltac h1_tac :=
  let i := fresh "i" in let Hn := fresh "Hn" in
  intros i ? Hn; pick_row i Hn; inversion Hn; subst; qle.
Ltac h2_tac :=
  let i := fresh "i" in intros i; do 4 (destruct i as [|i]; [qle|]); qle.
Ltac h3_tac :=
  let i := fresh "i" in let Hn := fresh "Hn" in let Hc := fresh "Hc" in
  intros i ? ? Hn Hc _; pick_row i Hn; inversion Hn; subst;
  cbv in Hc; try discriminate Hc; inversion Hc; subst; qle.

(* ---- R1. Revision 5's rule meets P5: C14 with rows_rev5 -------------------------------- *)

Definition R1 : Prop := forall M, 1 <= M -> forall h rs T E lead,
  rows_rev5 M h = Some rs -> timed rs T E lead ->
  forall i r, nth_error rs i = Some r -> within_count rs T E lead i r.

(* The counterexample: W2's history, where revision 5's rule adds the 1 ms link to an L
   that a sample already moved to 2. True times 0, 2, 2; E = lead = 0. *)
Definition r1_history : history := w2.
Definition r1_last : row := (0, 3, Some k1).
Definition r1_rows : list row := [(0, 0, None); (2, 2, None); r1_last].

Lemma r1_rows_ok : rows_rev5 2 r1_history = Some r1_rows.
Proof. vm_compute. reflexivity. Qed.

Lemma r1_timed : timed r1_rows t_0_2 0%Q 0%Q.
Proof. timed_tac. Qed.

(* L is 3, above the bound 2 + 0 + 0 * 1. *)
Lemma r1_breaks : ~ within_count r1_rows t_0_2 0%Q 0%Q 2 r1_last.
Proof. apply Qlt_not_le. vm_compute. reflexivity. Qed.

Theorem R1_refuted : ~ R1.
Proof.
  intros H. apply r1_breaks.
  apply (H 2 ltac:(lia) r1_history r1_rows t_0_2 0%Q 0%Q r1_rows_ok r1_timed).
  reflexivity.
Qed.

(* ---- R2. The anchored rule equals revision 5's with one operation in flight ------------ *)

(* At most one link is pending at any time, counting from n pending. *)
Fixpoint flight (n : nat) (h : history) : bool :=
  match h with
  | [] => true
  | Sample _ None :: rest => flight n rest
  | Sample _ (Some _) :: rest => flight (pred n) rest
  | Release _ :: rest => flight (pred n) rest
  | Issue _ _ :: rest => match n with O => flight 1 rest | S _ => false end
  end.

Definition one_in_flight (h : history) : bool := flight 0 h.

Definition R2 : Prop := forall M, 1 <= M -> forall h,
  one_in_flight h = true -> rows M h = rows_rev5 M h.

(* The same history has one link in flight; the anchored rule ends at 2, revision 5's
   at 3. *)
Lemma r2_one_in_flight : one_in_flight r1_history = true.
Proof. reflexivity. Qed.

Lemma r2_differs :
  rows 2 r1_history = Some [(0, 0, None); (2, 2, None); (0, 2, Some k1)]
  /\ rows_rev5 2 r1_history = Some [(0, 0, None); (2, 2, None); (0, 3, Some k1)].
Proof. split; vm_compute; reflexivity. Qed.

Theorem R2_refuted : ~ R2.
Proof.
  intros H. specialize (H 2 ltac:(lia) r1_history r2_one_in_flight).
  vm_compute in H. discriminate H.
Qed.

(* ---- R3. Anchoring at delivery meets P6 and P5: C6 and C14 with rows_late -------------- *)

(* Why the late rule changed. Its first form, L := max(L, L + d, s), is revision 5's rule
   on every link a well-formed history can hold, since those have d >= 0. So R3 on that
   form repeated R1 and refuted no second rule (statements review, F2). *)
Lemma late_v1_is_rev5 : forall l k s, 0 <= dur k -> late_v1 l k s = rev5 l k s.
Proof. intros l k s Hd. unfold late_v1, rev5. lia. Qed.

(* C6's upper bound, read on the late rule's rows. *)
Definition R3 : Prop := forall M, 1 <= M -> forall h rs i r,
  rows_late M h = Some rs -> nth_error rs i = Some r ->
  exists j rj, (j <= i)%nat /\ nth_error rs j = Some rj
    /\ (after r <= reading rj
        \/ exists k, credit rj = Some k /\ after r <= anchor k + dur k).

(* A 1 ms link credited by a sample reading 5. The late rule adds the 1 ms to the reading
   and gives 6; the readings are 0 and 5 and the one credited deadline is 0 + 1, so the
   peak is 5. *)
Definition r3_history : history := [Sample 0 None; Issue 0 1; Sample 5 (Some 0%nat)].
Definition r3_last : row := (5, 6, Some k1).
Definition r3_rows : list row := [(0, 0, None); r3_last].

Lemma r3_rows_ok : rows_late 2 r3_history = Some r3_rows.
Proof. vm_compute. reflexivity. Qed.

Lemma r3_peak : peak r3_rows 1 = 5 /\ after r3_last = 6.
Proof. split; vm_compute; reflexivity. Qed.

(* The late rule is a second rule: on this history revision 5's rule gives 5, and so does
   the anchored rule. *)
Lemma r3_differs :
  rows_rev5 2 r3_history = Some [(0, 0, None); (5, 5, Some k1)]
  /\ rows 2 r3_history = Some [(0, 0, None); (5, 5, Some k1)].
Proof. split; vm_compute; reflexivity. Qed.

Theorem R3_refuted : ~ R3.
Proof.
  intros H.
  destruct (H 2 ltac:(lia) r3_history r3_rows 1%nat r3_last r3_rows_ok eq_refl)
    as [j [rj [_ [Hn Hor]]]].
  pick_row j Hn; inversion Hn; subst; destruct Hor as [Hle | [k [Hc Hle]]];
    try (cbv in Hc; try discriminate Hc; inversion Hc; subst);
    vm_compute in Hle; apply Hle; reflexivity.
Qed.

(* C14 on the late rule's rows. *)
Definition R3b : Prop := forall M, 1 <= M -> forall h rs T E lead,
  rows_late M h = Some rs -> timed rs T E lead ->
  forall i r, nth_error rs i = Some r -> within_count rs T E lead i r.

(* The same history with true times 0, 5 and E = lead = 0: the timer fires 4 ms late and
   the reading is exact, yet L is 6, above the bound 5 + 0 + 0 * 1. *)
Definition t_0_5 (i : nat) : Q := match i with O => 0%Q | _ => 5%Q end.

Lemma r3_timed : timed r3_rows t_0_5 0%Q 0%Q.
Proof. timed_tac. Qed.

Lemma r3_breaks : ~ within_count r3_rows t_0_5 0%Q 0%Q 1 r3_last.
Proof. apply Qlt_not_le. vm_compute. reflexivity. Qed.

Theorem R3b_refuted : ~ R3b.
Proof.
  intros H. apply r3_breaks.
  apply (H 2 ltac:(lia) r3_history r3_rows t_0_5 0%Q 0%Q r3_rows_ok r3_timed).
  reflexivity.
Qed.

(* The dossier's overlap history W1 under the late rule: 13, then 23. C6 allows 10. *)
Lemma r3_overlap :
  rows_late max_link w1
  = Some [(0, 0, None); (3, 13, Some k10); (4, 23, Some k10)].
Proof. vm_compute. reflexivity. Qed.

(* ---- R4. C14 without 0 <= lead --------------------------------------------------------- *)

Definition R4 : Prop := forall M, 1 <= M -> forall h rs T E lead,
  rows M h = Some rs -> hyp_H1 rs T E -> hyp_H2 T -> hyp_H3 rs T lead ->
  forall i r, nth_error rs i = Some r -> within_count rs T E lead i r.

(* A 1 ms link credited 2 ms later; true times 0, 2; E = 0; lead = -1. *)
Definition r4_history : history := [Sample 0 None; Issue 0 1; Sample 2 (Some 0%nat)].
Definition r4_last : row := (2, 2, Some k1).
Definition r4_rows : list row := [(0, 0, None); r4_last].
Definition r4_lead : Q := (-1)%Q.

Lemma r4_rows_ok : rows 2 r4_history = Some r4_rows.
Proof. vm_compute. reflexivity. Qed.

Lemma r4_H1 : hyp_H1 r4_rows t_0_2 0%Q.
Proof. h1_tac. Qed.

Lemma r4_H2 : hyp_H2 t_0_2.
Proof. h2_tac. Qed.

Lemma r4_H3 : hyp_H3 r4_rows t_0_2 r4_lead.
Proof. h3_tac. Qed.

(* The dropped hypothesis is the one that fails. *)
Lemma r4_H0_fails : ~ (0 <= r4_lead)%Q.
Proof. apply Qlt_not_le. vm_compute. reflexivity. Qed.

(* L is 2, above the bound 2 + 0 + (-1) * 1. *)
Lemma r4_breaks : ~ within_count r4_rows t_0_2 0%Q r4_lead 1 r4_last.
Proof. apply Qlt_not_le. vm_compute. reflexivity. Qed.

Theorem R4_refuted : ~ R4.
Proof.
  intros H. apply r4_breaks.
  apply (H 2 ltac:(lia) r4_history r4_rows t_0_2 0%Q r4_lead r4_rows_ok r4_H1 r4_H2 r4_H3).
  reflexivity.
Qed.

(* ---- R5. C14 without H2 ---------------------------------------------------------------- *)

Definition R5 : Prop := forall M, 1 <= M -> forall h rs T E lead,
  rows M h = Some rs -> (0 <= lead)%Q -> hyp_H1 rs T E -> hyp_H3 rs T lead ->
  forall i r, nth_error rs i = Some r -> within_count rs T E lead i r.

(* Readings 5 then 0 with true times 5 then 0: true time goes backwards. *)
Definition r5_history : history := [Sample 5 None; Sample 0 None].
Definition r5_last : row := (0, 5, None).
Definition r5_rows : list row := [(5, 5, None); r5_last].
Definition t_5_0 (i : nat) : Q := match i with O => 5%Q | _ => 0%Q end.

Lemma r5_rows_ok : rows 2 r5_history = Some r5_rows.
Proof. vm_compute. reflexivity. Qed.

Lemma r5_H0 : (0 <= 0)%Q.
Proof. qle. Qed.

Lemma r5_H1 : hyp_H1 r5_rows t_5_0 0%Q.
Proof. h1_tac. Qed.

Lemma r5_H3 : hyp_H3 r5_rows t_5_0 0%Q.
Proof. h3_tac. Qed.

Lemma r5_H2_fails : ~ hyp_H2 t_5_0.
Proof. intros H. apply (Qlt_not_le _ _ (eq_refl : (t_5_0 1 < t_5_0 0)%Q)). apply H. Qed.

(* L is 5, above the bound 0 + 0 + 0 * 0. *)
Lemma r5_breaks : ~ within_count r5_rows t_5_0 0%Q 0%Q 1 r5_last.
Proof. apply Qlt_not_le. vm_compute. reflexivity. Qed.

Theorem R5_refuted : ~ R5.
Proof.
  intros H. apply r5_breaks.
  apply (H 2 ltac:(lia) r5_history r5_rows t_5_0 0%Q 0%Q r5_rows_ok r5_H0 r5_H1 r5_H3).
  reflexivity.
Qed.

(* ---- R6. C14 without H3 ---------------------------------------------------------------- *)

Definition R6 : Prop := forall M, 1 <= M -> forall h rs T E lead,
  rows M h = Some rs -> (0 <= lead)%Q -> hyp_H1 rs T E -> hyp_H2 T ->
  forall i r, nth_error rs i = Some r -> within_count rs T E lead i r.

(* W1, the overlap history, with true times 0, 5, 5: both 10 ms timers fire 5 ms early
   and no allowance covers it. E = lead = 0. *)
Definition r6_history : history := w1.
Definition r6_row : row := (3, 10, Some k10).

Lemma r6_rows_ok : rows max_link r6_history = Some w1_rows.
Proof. exact w1_rows_ok. Qed.

Lemma r6_H0 : (0 <= 0)%Q.
Proof. qle. Qed.

Lemma r6_H1 : hyp_H1 w1_rows t_0_5 0%Q.
Proof. h1_tac. Qed.

Lemma r6_H2 : hyp_H2 t_0_5.
Proof. h2_tac. Qed.

Lemma r6_H3_fails : ~ hyp_H3 w1_rows t_0_5 0%Q.
Proof.
  intros H.
  apply (Qlt_not_le _ _ (eq_refl : (t_0_5 1 < t_0_5 0 + inject_Z 10 - 0)%Q)).
  apply (H 1%nat r6_row k10); reflexivity.
Qed.

(* L is 10 at row 1, above the bound 5 + 0 + 0 * 1. *)
Lemma r6_breaks : ~ within_count w1_rows t_0_5 0%Q 0%Q 1 r6_row.
Proof. apply Qlt_not_le. vm_compute. reflexivity. Qed.

Theorem R6_refuted : ~ R6.
Proof.
  intros H. apply r6_breaks.
  apply (H max_link ltac:(vm_compute; discriminate) r6_history w1_rows t_0_5 0%Q 0%Q
           r6_rows_ok r6_H0 r6_H1 r6_H2).
  reflexivity.
Qed.

(* ---- R7. C14 without H1 ---------------------------------------------------------------- *)

Definition R7 : Prop := forall M, 1 <= M -> forall h rs T E lead,
  rows M h = Some rs -> (0 <= lead)%Q -> hyp_H2 T -> hyp_H3 rs T lead ->
  forall i r, nth_error rs i = Some r -> within_count rs T E lead i r.

(* One sample reading 5 at true time 0: the clock is 5 ms ahead and E = 0 does not
   cover it. *)
Definition r7_history : history := [Sample 5 None].
Definition r7_row : row := (5, 5, None).
Definition r7_rows : list row := [r7_row].
Definition t_0 (i : nat) : Q := 0%Q.

Lemma r7_rows_ok : rows 2 r7_history = Some r7_rows.
Proof. vm_compute. reflexivity. Qed.

Lemma r7_H0 : (0 <= 0)%Q.
Proof. qle. Qed.

Lemma r7_H2 : hyp_H2 t_0.
Proof. intros i. qle. Qed.

Lemma r7_H3 : hyp_H3 r7_rows t_0 0%Q.
Proof. h3_tac. Qed.

Lemma r7_H1_fails : ~ hyp_H1 r7_rows t_0 0%Q.
Proof.
  intros H.
  apply (Qlt_not_le _ _ (eq_refl : (t_0 0 + 0 < inject_Z (reading r7_row))%Q)).
  apply (H 0%nat r7_row). reflexivity.
Qed.

(* L is 5, above the bound 0 + 0 + 0 * 0. *)
Lemma r7_breaks : ~ within_count r7_rows t_0 0%Q 0%Q 0 r7_row.
Proof. apply Qlt_not_le. vm_compute. reflexivity. Qed.

Theorem R7_refuted : ~ R7.
Proof.
  intros H. apply r7_breaks.
  apply (H 2 ltac:(lia) r7_history r7_rows t_0 0%Q 0%Q r7_rows_ok r7_H0 r7_H2 r7_H3).
  reflexivity.
Qed.
