(* The clock rule (P-A): non-vacuity of statements C1 to C16 and C12a.

   For each statement of Statements.v, a concrete instance of its hypotheses, proved to
   hold, and the statement's conclusion checked on that instance. The witnesses are W1 to
   W9 of the dossier's section 5, followed by its negative controls. Every proof here is
   complete and is checked by the kernel. This file does not import Statements.v, so no
   placeholder can reach it. *)

From Coq Require Import ZArith QArith Qround List Bool Lia.
From ClockRule Require Import Defs.
Import ListNotations.
Open Scope Z_scope.

(* ---- Tactics for concrete instances ---------------------------------------------------- *)

Ltac qle := apply Qle_bool_imp_le; vm_compute; reflexivity.
Ltac zle := apply Zle_bool_imp_le; vm_compute; reflexivity.
Ltac zlt := apply Z.ltb_lt; vm_compute; reflexivity.

(* Split on which row a hypothesis `nth_error rs i = Some r` names. *)
Ltac pick_row i Hn := repeat (destruct i as [|i]; cbv in Hn; try discriminate Hn).

Ltac timed_tac :=
  constructor;
  [ qle
  | let i := fresh "i" in let Hn := fresh "Hn" in
    intros i ? Hn; pick_row i Hn; inversion Hn; subst; qle
  | let i := fresh "i" in
    intros i; do 4 (destruct i as [|i]; [qle|]); qle
  | let i := fresh "i" in let Hn := fresh "Hn" in let Hc := fresh "Hc" in
    intros i ? ? Hn Hc _; pick_row i Hn; inversion Hn; subst;
    cbv in Hc; try discriminate Hc; inversion Hc; subst; qle ].

Ltac chain_tac :=
  cbn; repeat split; try lia; try (intro; first [reflexivity | discriminate]).

(* ---- W1, overlap: two 10 ms sleeps issued in one turn ---------------------------------- *)

Definition w1_head : history :=
  [Sample 0 None; Issue 0 10; Issue 1 10; Sample 3 (Some 0%nat)].
Definition w1 : history := w1_head ++ [Sample 4 (Some 1%nat)].

Definition k10 : link := {| anchor := 0; dur := 10; born := 0 |}.
Definition w1_rows : list row := [(0, 0, None); (3, 10, Some k10); (4, 10, Some k10)].

Lemma w1_rows_ok : rows max_link w1 = Some w1_rows.
Proof. vm_compute. reflexivity. Qed.

(* W1 needs a link limit of at least 10: at M = 2 it is ill-formed. *)
Lemma w1_needs_limit : rows 2 w1 = None.
Proof. vm_compute. reflexivity. Qed.

(* True times 0, 10, 10. *)
Definition t_0_10 (i : nat) : Q := match i with O => 0%Q | _ => 10%Q end.
(* True times 0, 9, 9: both timers fire 1 ms early. *)
Definition t_0_9 (i : nat) : Q := match i with O => 0%Q | _ => 9%Q end.

Lemma w1_timed : timed w1_rows t_0_10 0%Q 0%Q.
Proof. timed_tac. Qed.

Lemma w1_timed_early : timed w1_rows t_0_9 0%Q 1%Q.
Proof. timed_tac. Qed.

(* ---- W2, M5's case: a reading that goes backwards -------------------------------------- *)

Definition w2 : history :=
  [Sample 0 None; Issue 0 1; Sample 2 None; Sample 0 (Some 0%nat)].
Definition k1 : link := {| anchor := 0; dur := 1; born := 0 |}.
Definition w2_rows : list row := [(0, 0, None); (2, 2, None); (0, 2, Some k1)].

Lemma w2_rows_ok : rows 2 w2 = Some w2_rows.
Proof. vm_compute. reflexivity. Qed.

(* True times 0, 2, 2. *)
Definition t_0_2 (i : nat) : Q := match i with O => 0%Q | _ => 2%Q end.

Lemma w2_timed : timed w2_rows t_0_2 0%Q 0%Q.
Proof. timed_tac. Qed.

(* ---- W3, a chain at M = 2: a 3 ms sleep cut as 2 then 1 -------------------------------- *)

Definition w3_head : history :=
  [Sample 0 None; Issue 0 2; Sample 0 (Some 0%nat); Issue 1 1].
Definition w3 : history := w3_head ++ [Sample 0 (Some 1%nat)].
Definition k3a : link := {| anchor := 0; dur := 2; born := 0 |}.
Definition k3b : link := {| anchor := 2; dur := 1; born := 1 |}.
Definition w3_rows : list row := [(0, 0, None); (0, 2, Some k3a); (0, 3, Some k3b)].

(* Every link belongs to sleep 0. *)
Definition one_sleep (id : nat) : option nat := Some 0%nat.
Definition total_3 (sid : nat) : duration := Millis 3.
Definition w3_sleep : sleep :=
  {| total := Millis 3; remaining := Millis 0; first_anchor := 0;
     credited := [2; 1]; current := None |}.

Lemma w3_rows_ok : rows 2 w3 = Some w3_rows.
Proof. vm_compute. reflexivity. Qed.

Lemma w3_chained : chained 2 one_sleep total_3 w3.
Proof.
  split; [vm_compute; discriminate|].
  split; [intros; discriminate|].
  intros sid; destruct sid; chain_tac.
Qed.

Lemma w3_sleep_ok : sleep_of 2 one_sleep total_3 0 w3 = Some w3_sleep.
Proof. vm_compute. reflexivity. Qed.

Lemma w3_delivered : delivered w3_sleep.
Proof. repeat split. discriminate. Qed.

(* True times 0, 2, 3. *)
Definition t_0_2_3 (i : nat) : Q :=
  match i with O => 0%Q | S O => 2%Q | _ => 3%Q end.

Lemma w3_timed : timed w3_rows t_0_2_3 0%Q 0%Q.
Proof. timed_tac. Qed.

(* True times 0, 1, 1 with lead 1: each link's timer fires 1 ms early. *)
Definition t_0_1 (i : nat) : Q := match i with O => 0%Q | _ => 1%Q end.

Lemma w3_timed_early : timed w3_rows t_0_1 0%Q 1%Q.
Proof. timed_tac. Qed.

(* ---- W4, a 0 ms sleep ------------------------------------------------------------------ *)

Definition w4 : history := [Sample 5 None; Issue 0 0; Sample 1 (Some 0%nat)].
Definition k4 : link := {| anchor := 5; dur := 0; born := 0 |}.
Definition w4_rows : list row := [(5, 5, None); (1, 5, Some k4)].
Definition total_0 (sid : nat) : duration := Millis 0.
Definition w4_sleep : sleep :=
  {| total := Millis 0; remaining := Millis 0; first_anchor := 5;
     credited := [0]; current := None |}.

Lemma w4_rows_ok : rows 2 w4 = Some w4_rows.
Proof. vm_compute. reflexivity. Qed.

Lemma w4_chained : chained 2 one_sleep total_0 w4.
Proof.
  split; [vm_compute; discriminate|].
  split; [intros; discriminate|].
  intros sid; destruct sid; chain_tac.
Qed.

Lemma w4_sleep_ok : sleep_of 2 one_sleep total_0 0 w4 = Some w4_sleep.
Proof. vm_compute. reflexivity. Qed.

Lemma w4_delivered : delivered w4_sleep.
Proof. repeat split. discriminate. Qed.

(* ---- W5, a Forever sleep at M = 2: links 2, 2 credited and a third pending ------------- *)

Definition w5 : history :=
  [Sample 0 None; Issue 0 2; Sample 0 (Some 0%nat); Issue 1 2; Sample 0 (Some 1%nat);
   Issue 2 2].
Definition k5b : link := {| anchor := 2; dur := 2; born := 1 |}.
Definition w5_rows : list row := [(0, 0, None); (0, 2, Some k3a); (0, 4, Some k5b)].
Definition total_forever (sid : nat) : duration := Forever.
Definition w5_sleep : sleep :=
  {| total := Forever; remaining := Forever; first_anchor := 0;
     credited := [2; 2]; current := Some 2%nat |}.

Lemma w5_rows_ok : rows 2 w5 = Some w5_rows.
Proof. vm_compute. reflexivity. Qed.

Lemma w5_chained : chained 2 one_sleep total_forever w5.
Proof.
  split; [vm_compute; discriminate|].
  split; [intros; discriminate|].
  intros sid; destruct sid; chain_tac.
Qed.

Lemma w5_sleep_ok : sleep_of 2 one_sleep total_forever 0 w5 = Some w5_sleep.
Proof. vm_compute. reflexivity. Qed.

(* remaining is still Forever after two credits, and the sleep is not delivered. *)
Lemma w5_not_delivered : remaining w5_sleep = Forever /\ ~ delivered w5_sleep.
Proof. split; [reflexivity|]. intros [H _]. discriminate H. Qed.

(* ---- W6, release ----------------------------------------------------------------------- *)

Definition w6 : history := [Sample 0 None; Issue 0 10; Release 0; Sample 0 None].
Definition w6_rows : list row := [(0, 0, None); (0, 0, None)].

Lemma w6_rows_ok : rows max_link w6 = Some w6_rows.
Proof. vm_compute. reflexivity. Qed.

Lemma w6_erased : erase w6 = [Sample 0 None; Sample 0 None].
Proof. vm_compute. reflexivity. Qed.

(* ---- W7, the limit, at M = max_link ---------------------------------------------------- *)

(* W7 as the dossier gives it. *)
Definition w7 : history :=
  [Sample (max_safe - 5) None; Issue 0 max_link; Sample 0 (Some 0%nat)].
Definition k7 : link := {| anchor := max_safe - 5; dur := max_link; born := 0 |}.
Definition w7_rows : list row :=
  [(max_safe - 5, max_safe - 5, None); (0, max_safe - 5 + max_link, Some k7)].

Lemma w7_rows_ok : rows max_link w7 = Some w7_rows.
Proof. vm_compute. reflexivity. Qed.

(* What the dossier says of W7 holds: L at row 0 is at most max_safe, and the candidate at
   row 1 is below 2^54 and above max_safe. *)
Lemma w7_as_described :
  max_safe - 5 <= max_safe
  /\ anchor k7 + dur k7 < 2 ^ 54
  /\ max_safe < anchor k7 + dur k7.
Proof. repeat split; first [zle | zlt]. Qed.

(* W7's first reading, max_safe - 5, is above 8.64e15, so no host clock produces W7. C12a
   and C12 ask nothing of that reading, so W7 is an instance of both; W9 below is the
   instance whose readings are all in range. *)
Lemma w7_reading_out_of_range : ~ Z.abs (max_safe - 5) <= max_time.
Proof. vm_compute. intros H. apply H. reflexivity. Qed.

(* The two limits compared: every time value is exact in a double, and the largest value
   C12a allows is below 2^54. *)
Lemma max_time_below_max_safe : max_time < max_safe.
Proof. zlt. Qed.

Lemma limit_below_2_54 : max_safe + max_link < 2 ^ 54.
Proof. zlt. Qed.

(* ---- W9, the limit reached from in-range readings -------------------------------------- *)

(* From a first reading of max_time, the largest a host clock gives, L passes max_safe
   only after 170,991 links of the largest length, each credited before the next is
   issued. A history that long is not evaluated here: links_run proves its rows for every
   length, and the witness instantiates that lemma. *)

(* n links of d ms with ids j, j + 1, ..., each credited by a sample reading 0. *)
Fixpoint links (d : Z) (j n : nat) : history :=
  match n with
  | O => []
  | S n' => Issue j d :: Sample 0 (Some j) :: links d (S j) n'
  end.

(* Their rows, from L = l with c samples applied: each link is anchored at the L before
   it and moves L by d. *)
Fixpoint link_rows (d l : Z) (c n : nat) : list row :=
  match n with
  | O => []
  | S n' => (0, l + d, Some {| anchor := l; dur := d; born := pred c |})
            :: link_rows d (l + d) (S c) n'
  end.

Lemma mem_id_below : forall j ids,
  (forall x, In x ids -> (x < j)%nat) -> mem_id j ids = false.
Proof.
  intros j ids H. unfold mem_id. induction ids as [|x xs IH]; [reflexivity|].
  cbn [existsb]. rewrite IH by (intros y Hy; apply H; right; exact Hy).
  assert (Hx : (x < j)%nat) by (apply H; left; reflexivity).
  replace (Nat.eqb j x) with false; [reflexivity|].
  symmetry. apply Nat.eqb_neq. lia.
Qed.

Lemma links_run : forall M d n l c j ids,
  0 <= d <= M -> 0 <= l ->
  (forall x, In x ids -> (x < j)%nat) ->
  run_with anchored M {| L := l; count := c; pending := []; used := ids |} (links d j n)
  = Some (link_rows d l c n).
Proof.
  intros M d n. induction n as [|n IH]; intros l c j ids Hd Hl Hids; [reflexivity|].
  cbn [links run_with step_with L count pending used].
  rewrite (mem_id_below j ids Hids).
  replace (0 <=? d) with true by (symmetry; apply Z.leb_le; lia).
  replace (d <=? M) with true by (symmetry; apply Z.leb_le; lia).
  cbn [negb andb app find_link remove_link L count pending used].
  rewrite Nat.eqb_refl.
  unfold anchored. cbn [anchor dur].
  replace (Z.max (Z.max l (l + d)) 0) with (l + d) by lia.
  fold anchored.
  rewrite (IH (l + d) (S c) (S j) (j :: ids) Hd ltac:(lia)).
  - reflexivity.
  - intros x [Hx | Hx]; [lia | specialize (Hids x Hx); lia].
Qed.

Lemma link_rows_nth : forall d n l c i, (i < n)%nat ->
  nth_error (link_rows d l c n) i
  = Some (0, l + (Z.of_nat i + 1) * d,
          Some {| anchor := l + Z.of_nat i * d; dur := d; born := pred (c + i) |}).
Proof.
  intros d n. induction n as [|n IH]; intros l c i Hi; [lia|].
  destruct i as [|i]; cbn [link_rows nth_error].
  - cbn [Z.of_nat]. rewrite Nat.add_0_r.
    replace (l + (0 + 1) * d) with (l + d) by ring.
    replace (l + 0 * d) with l by ring. reflexivity.
  - rewrite IH by lia. rewrite Nat2Z.inj_succ.
    replace (c + S i)%nat with (S c + i)%nat by lia.
    replace (l + (Z.succ (Z.of_nat i) + 1) * d) with (l + d + (Z.of_nat i + 1) * d)
      by ring.
    replace (l + Z.succ (Z.of_nat i) * d) with (l + d + Z.of_nat i * d) by ring.
    reflexivity.
Qed.

(* W9 with n links, and its rows. *)
Definition w9 (n : nat) : history := Sample max_time None :: links max_link 0 n.
Definition w9_rows (n : nat) : list row :=
  (max_time, max_time, None) :: link_rows max_link max_time 1 n.

Lemma w9_rows_ok : forall n, rows max_link (w9 n) = Some (w9_rows n).
Proof.
  intros n. unfold rows, rows_with, w9, w9_rows, start.
  rewrite links_run; [reflexivity | | | intros x []]; unfold max_link, max_time; lia.
Qed.

(* Row i + 1 of W9 credits link i. *)
Definition w9_link (i : nat) : link :=
  {| anchor := max_time + Z.of_nat i * max_link; dur := max_link; born := i |}.
Definition w9_row (i : nat) : row :=
  (0, max_time + (Z.of_nat i + 1) * max_link, Some (w9_link i)).

Lemma w9_rows_nth : forall n i, (i < n)%nat ->
  nth_error (w9_rows n) (S i) = Some (w9_row i).
Proof.
  intros n i Hi. unfold w9_rows, w9_row, w9_link. cbn [nth_error].
  rewrite link_rows_nth by exact Hi. reflexivity.
Qed.

(* The hypotheses of C12 at the row that credits link n of W9, the stricter hypothesis on
   readings that C12 had before the review (every reading up to the row within max_time in
   magnitude), and C12's conclusion with the candidate above max_safe. *)
Definition C12_on_w9 (n : nat) : Prop :=
  1 <= max_link <= max_link
  /\ rows max_link (w9 (S n)) = Some (w9_rows (S n))
  /\ nth_error (w9_rows (S n)) (S n) = Some (w9_row n)
  /\ (forall j rj, (j < S n)%nat -> nth_error (w9_rows (S n)) j = Some rj ->
        after rj <= max_safe)
  /\ (forall j rj, (j <= S n)%nat -> nth_error (w9_rows (S n)) j = Some rj ->
        Z.abs (reading rj) <= max_time)
  /\ (forall r0, nth_error (w9_rows (S n)) 0 = Some r0 -> - max_time <= reading r0)
  /\ reading (w9_row n) <= max_time
  /\ (* conclusion *)
     - max_time <= anchor (w9_link n) <= max_safe
  /\ - max_time <= anchor (w9_link n) + dur (w9_link n) <= max_safe + max_link
  /\ - max_time <= after (w9_row n) <= max_safe + max_link
  /\ (* the case C12 is for: the deadline and the new L are above max_safe *)
     max_safe < anchor (w9_link n) + dur (w9_link n)
  /\ max_safe < after (w9_row n).

(* It holds for the one n at which n links stay within max_safe and one more does not. *)
Lemma w9_at_limit : forall n,
  max_time + Z.of_nat n * max_link <= max_safe ->
  max_safe < max_time + (Z.of_nat n + 1) * max_link ->
  C12_on_w9 n.
Proof.
  intros n Hin Hout. unfold C12_on_w9.
  split; [unfold max_link; lia|]. split; [apply w9_rows_ok|].
  split; [apply w9_rows_nth; lia|].
  split.
  { intros j rj Hj Hn. destruct j as [|j].
    - inversion Hn; subst. cbn. unfold max_time, max_safe. lia.
    - rewrite w9_rows_nth in Hn by lia. inversion Hn; subst.
      unfold w9_row, after. cbn [fst snd].
      unfold max_time, max_safe, max_link in *. lia. }
  split.
  { intros j rj Hj Hn. destruct j as [|j].
    - inversion Hn; subst. cbn. discriminate.
    - rewrite w9_rows_nth in Hn by lia. inversion Hn; subst. cbn. discriminate. }
  split; [intros r0 Hn; inversion Hn; subst; cbn; discriminate|].
  split; [cbn; discriminate|].
  unfold w9_row, w9_link, after. cbn [fst snd anchor dur].
  unfold max_time, max_safe, max_link in *. lia.
Qed.

(* 170,990 links stay within max_safe; link 170,991 is the first whose deadline passes it. *)
Definition w9_links : nat := Z.to_nat 170990.

Lemma w9_links_value : Z.of_nat w9_links = 170990.
Proof. unfold w9_links. apply Z2Nat.id. discriminate. Qed.

(* The last rows of W1, W2 and W3, named so they can be read inside rational formulas. *)
Definition w1_last : row := (4, 10, Some k10).
Definition w2_last : row := (0, 2, Some k1).
Definition w3_last : row := (0, 3, Some k3b).

(* ---- One instance per statement -------------------------------------------------------- *)

(* C1 on W1 cut before its last sample. *)
Theorem C1_inhabited :
  1 <= max_link
  /\ rows max_link (w1_head ++ [Sample 4 (Some 1%nat)]) = Some w1_rows
  /\ (* conclusion *)
     rows max_link w1_head = Some [(0, 0, None); (3, 10, Some k10)]
  /\ w1_rows = [(0, 0, None); (3, 10, Some k10)] ++ [(4, 10, Some k10)].
Proof. repeat split; first [zle | vm_compute; reflexivity]. Qed.

(* C2 on W8: 1/5 rounds up to 1, not down to 0, and 3 stays 3. *)
Theorem C2_inhabited :
  (0 <= 1 # 5)%Q
  /\ (* conclusion *)
     Qceiling (1 # 5) = 1
  /\ (1 # 5 <= inject_Z (Qceiling (1 # 5)))%Q
  /\ (inject_Z (Qceiling (1 # 5)) < (1 # 5) + 1)%Q
  /\ (0 <= 3)%Q /\ (3 == inject_Z 3)%Q /\ Qceiling 3 = 3.
Proof. repeat split; vm_compute; first [reflexivity | intro; discriminate]. Qed.

(* The published lemmas C2 cites exist under these names in the pinned library. *)
Theorem C2_sources :
  (forall x : Q, (x <= inject_Z (Qceiling x))%Q)
  /\ (forall x : Q, (inject_Z (Qceiling x - 1) < x)%Q)
  /\ (forall z : Z, Qceiling (inject_Z z) = z).
Proof. exact (conj Qle_ceiling (conj Qceiling_lt Qceiling_Z)). Qed.

(* C3 on W1, row 2, and on W2, row 2. *)
Theorem C3_inhabited :
  1 <= max_link /\ rows max_link w1 = Some w1_rows
  /\ nth_error w1_rows 2 = Some (4, 10, Some k10)
  /\ (* conclusion *) after (4, 10, Some k10) = peak w1_rows 2
  /\ 1 <= 2 /\ rows 2 w2 = Some w2_rows
  /\ nth_error w2_rows 2 = Some (0, 2, Some k1)
  /\ (* conclusion *) after (0, 2, Some k1) = peak w2_rows 2.
Proof. repeat split; first [zle | vm_compute; reflexivity]. Qed.

(* C4 on W2, rows 1 and 2: the reading falls from 2 to 0 and L stays 2. *)
Theorem C4_inhabited :
  1 <= 2 /\ rows 2 w2 = Some w2_rows /\ (1 <= 2)%nat
  /\ nth_error w2_rows 1 = Some (2, 2, None)
  /\ nth_error w2_rows 2 = Some (0, 2, Some k1)
  /\ (* conclusion *) after (2, 2, None) <= after (0, 2, Some k1).
Proof. repeat split; first [zle | lia | vm_compute; reflexivity]. Qed.

(* C5 on W2: L at row 2 is at least the reading of row 1, not only its own reading 0. *)
Theorem C5_inhabited :
  1 <= 2 /\ rows 2 w2 = Some w2_rows /\ (1 <= 2)%nat
  /\ nth_error w2_rows 2 = Some (0, 2, Some k1)
  /\ nth_error w2_rows 1 = Some (2, 2, None)
  /\ (* conclusion *) reading (2, 2, None) <= after (0, 2, Some k1).
Proof. repeat split; first [zle | lia | vm_compute; reflexivity]. Qed.

(* C6 on W1, row 2: L is 10, at least reading 0 of row 0, and row 1 shows 0 + 10. *)
Theorem C6_inhabited :
  1 <= max_link /\ rows max_link w1 = Some w1_rows
  /\ nth_error w1_rows 2 = Some (4, 10, Some k10)
  /\ (* conclusion *)
     (forall r0, nth_error w1_rows 0 = Some r0 -> reading r0 <= after (4, 10, Some k10))
  /\ (exists j rj, (j <= 2)%nat /\ nth_error w1_rows j = Some rj
        /\ (after (4, 10, Some k10) <= reading rj
            \/ exists k, credit rj = Some k
                 /\ after (4, 10, Some k10) <= anchor k + dur k)).
Proof.
  split; [zle|]. split; [vm_compute; reflexivity|]. split; [reflexivity|]. split.
  - intros r0 H. inversion H. subst. zle.
  - exists 1%nat, (3, 10, Some k10). split; [lia|]. split; [reflexivity|].
    right. exists k10. split; [reflexivity|]. zle.
Qed.

(* C7 on W1, row 2: both credited links have anchor 0, and L is at most 0 + 10. *)
Theorem C7_inhabited :
  1 <= max_link /\ rows max_link w1 = Some w1_rows
  /\ nth_error w1_rows 2 = Some (4, 10, Some k10)
  /\ (forall j rj k, (j <= 2)%nat -> nth_error w1_rows j = Some rj ->
        credit rj = Some k -> anchor k = 0)
  /\ (* conclusion *)
     (exists j rj, (j <= 2)%nat /\ nth_error w1_rows j = Some rj
        /\ (after (4, 10, Some k10) <= reading rj
            \/ exists k, credit rj = Some k /\ after (4, 10, Some k10) <= 0 + dur k)).
Proof.
  split; [zle|]. split; [vm_compute; reflexivity|]. split; [reflexivity|]. split.
  - intros j rj k _ Hn Hc. pick_row j Hn; inversion Hn; subst;
      cbv in Hc; try discriminate Hc; inversion Hc; reflexivity.
  - exists 1%nat, (3, 10, Some k10). split; [lia|]. split; [reflexivity|].
    right. exists k10. split; [reflexivity|]. zle.
Qed.

(* C8 on W1, row 1: the link of 10 ms anchored at 0 is credited and L is 10. *)
Theorem C8_inhabited :
  1 <= max_link /\ rows max_link w1 = Some w1_rows
  /\ nth_error w1_rows 1 = Some (3, 10, Some k10)
  /\ credit (3, 10, Some k10) = Some k10
  /\ (* conclusion *) anchor k10 + dur k10 <= after (3, 10, Some k10).
Proof. repeat split; first [zle | vm_compute; reflexivity]. Qed.

(* C9 on W3 (3 ms cut as 2, 1), on W4 (0 ms), and its last clause on W5 (Forever). *)
Theorem C9_inhabited :
  1 <= 2
  /\ chained 2 one_sleep total_3 w3
  /\ sleep_of 2 one_sleep total_3 0 w3 = Some w3_sleep
  /\ delivered w3_sleep
  /\ (* conclusion, d = 3 *)
     total w3_sleep = Millis 3
  /\ fold_right Z.add 0 (credited w3_sleep) = 3
  /\ Forall (fun c => 1 <= c <= 2) (credited w3_sleep)
  /\ chained 2 one_sleep total_0 w4
  /\ sleep_of 2 one_sleep total_0 0 w4 = Some w4_sleep
  /\ delivered w4_sleep
  /\ (* conclusion, d = 0 *)
     total w4_sleep = Millis 0 /\ credited w4_sleep = [0]
  /\ chained 2 one_sleep total_forever w5
  /\ sleep_of 2 one_sleep total_forever 0 w5 = Some w5_sleep
  /\ (* a Forever sleep with two credits is not delivered *)
     total w5_sleep = Forever /\ ~ delivered w5_sleep.
Proof.
  split; [lia|]. split; [exact w3_chained|]. split; [exact w3_sleep_ok|].
  split; [exact w3_delivered|]. split; [reflexivity|]. split; [reflexivity|].
  split; [repeat constructor; cbn; lia|].
  split; [exact w4_chained|]. split; [exact w4_sleep_ok|].
  split; [exact w4_delivered|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact w5_chained|]. split; [exact w5_sleep_ok|]. split; [reflexivity|].
  exact (proj2 w5_not_delivered).
Qed.

(* C10 on W3: the 3 ms sleep first anchored at 0 is delivered at L = 3. *)
Theorem C10_inhabited :
  1 <= 2
  /\ chained 2 one_sleep total_3 (w3_head ++ [Sample 0 (Some 1%nat)])
  /\ one_sleep 1%nat = Some 0%nat
  /\ sleep_of 2 one_sleep total_3 0 (w3_head ++ [Sample 0 (Some 1%nat)]) = Some w3_sleep
  /\ delivered w3_sleep /\ total w3_sleep = Millis 3
  /\ rows 2 (w3_head ++ [Sample 0 (Some 1%nat)])
     = Some ([(0, 0, None); (0, 2, Some k3a)] ++ [(0, 3, Some k3b)])
  /\ (* conclusion *) first_anchor w3_sleep + 3 <= after (0, 3, Some k3b).
Proof.
  split; [lia|]. split; [exact w3_chained|]. split; [reflexivity|].
  split; [exact w3_sleep_ok|]. split; [exact w3_delivered|]. split; [reflexivity|].
  split; [vm_compute; reflexivity|]. zle.
Qed.

(* C11 on W4: crediting the 0 ms link at reading 1 leaves L at max(5, 1) = 5. *)
Theorem C11_inhabited :
  1 <= 2 /\ rows 2 w4 = Some w4_rows
  /\ nth_error w4_rows 0 = Some (5, 5, None)
  /\ nth_error w4_rows 1 = Some (1, 5, Some k4)
  /\ credit (1, 5, Some k4) = Some k4 /\ dur k4 = 0
  /\ (* conclusion *) after (1, 5, Some k4) = Z.max (after (5, 5, None)) (reading (1, 5, Some k4)).
Proof. repeat split; first [zle | vm_compute; reflexivity]. Qed.

(* C12a on W7, row 1, at the shipped link limit: the candidate is above max_safe. *)
Theorem C12a_inhabited :
  1 <= max_link <= max_link
  /\ rows max_link w7 = Some w7_rows
  /\ nth_error w7_rows 1 = Some (0, max_safe - 5 + max_link, Some k7)
  /\ (forall j rj, (j < 1)%nat -> nth_error w7_rows j = Some rj -> after rj <= max_safe)
  /\ reading (0, max_safe - 5 + max_link, Some k7) <= max_time
  /\ (* conclusion *)
     anchor k7 <= max_safe /\ anchor k7 + dur k7 <= max_safe + max_link
  /\ after (0, max_safe - 5 + max_link, Some k7) <= max_safe + max_link
  /\ (* the case C12a is for *)
     max_safe < anchor k7 + dur k7.
Proof.
  split; [split; zle|]. split; [vm_compute; reflexivity|]. split; [reflexivity|].
  split; [intros j rj Hj Hn; pick_row j Hn; [inversion Hn; subst; zle | lia]|].
  repeat split; first [zle | zlt].
Qed.

(* C12 on W9 at the shipped link limit: every reading is a time value, and the row that
   credits the 170,991st link (link id 170,990, row 170,991) has its deadline and its new
   L above max_safe.
   Not evaluated: w9_at_limit holds for any length, and the two bounds below pick it. *)
Theorem C12_inhabited :
  Z.of_nat w9_links = 170990
  /\ max_time + 170990 * max_link <= max_safe < max_time + (170990 + 1) * max_link
  /\ C12_on_w9 w9_links.
Proof.
  split; [exact w9_links_value|]. split; [split; [zle | zlt]|].
  apply w9_at_limit; rewrite w9_links_value; [zle | zlt].
Qed.

(* C13 on W1 with both timers 1 ms early (depth 1, tight: 10 <= 9 + 0 + 1 * 1), on the
   chain W3 (depth 2) at lead 0, and on W3 with both timers 1 ms early: depth 2 and
   lead 1, tight at 3 = 1 + 0 + 1 * 2. The last is the case where the depth of the row a
   link was born at enters the bound. *)
Theorem C13_inhabited :
  1 <= max_link /\ rows max_link w1 = Some w1_rows
  /\ timed w1_rows t_0_9 0%Q 1%Q
  /\ nth_error w1_rows 2 = Some (4, 10, Some k10)
  /\ depth w1_rows 2 = 1%nat /\ credits w1_rows 2 = 2%nat
  /\ (* conclusion, with equality *)
     (inject_Z (after w1_last)
      == t_0_9 2 + 0 + 1 * inject_Z (Z.of_nat (depth w1_rows 2)))%Q
  /\ 1 <= 2 /\ rows 2 w3 = Some w3_rows
  /\ timed w3_rows t_0_2_3 0%Q 0%Q
  /\ nth_error w3_rows 2 = Some (0, 3, Some k3b)
  /\ depth w3_rows 2 = 2%nat
  /\ (* conclusion *)
     (inject_Z (after w3_last)
      <= t_0_2_3 2 + 0 + 0 * inject_Z (Z.of_nat (depth w3_rows 2)))%Q
  /\ timed w3_rows t_0_1 0%Q 1%Q
  /\ depth w3_rows 1 = 1%nat
  /\ (* conclusion, with equality *)
     (inject_Z (after w3_last)
      == t_0_1 2 + 0 + 1 * inject_Z (Z.of_nat (depth w3_rows 2)))%Q.
Proof.
  split; [zle|]. split; [exact w1_rows_ok|]. split; [exact w1_timed_early|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [lia|]. split; [exact w3_rows_ok|]. split; [exact w3_timed|].
  split; [reflexivity|]. split; [reflexivity|]. split; [qle|].
  split; [exact w3_timed_early|]. split; [reflexivity|]. vm_compute. reflexivity.
Qed.

(* C14 on W1 with exact timers (tight: 10 <= 10), on W1 with early timers (slack:
   10 <= 9 + 1 * 2), and on W2. *)
Theorem C14_inhabited :
  1 <= max_link /\ rows max_link w1 = Some w1_rows
  /\ timed w1_rows t_0_10 0%Q 0%Q
  /\ nth_error w1_rows 2 = Some (4, 10, Some k10)
  /\ (* conclusion, with equality *)
     (inject_Z (after w1_last)
      == t_0_10 2 + 0 + 0 * inject_Z (Z.of_nat (credits w1_rows 2)))%Q
  /\ timed w1_rows t_0_9 0%Q 1%Q
  /\ (* conclusion, strict *)
     (inject_Z (after w1_last)
      < t_0_9 2 + 0 + 1 * inject_Z (Z.of_nat (credits w1_rows 2)))%Q
  /\ 1 <= 2 /\ rows 2 w2 = Some w2_rows
  /\ timed w2_rows t_0_2 0%Q 0%Q
  /\ nth_error w2_rows 2 = Some (0, 2, Some k1)
  /\ (* conclusion *)
     (inject_Z (after w2_last)
      <= t_0_2 2 + 0 + 0 * inject_Z (Z.of_nat (credits w2_rows 2)))%Q.
Proof.
  split; [zle|]. split; [exact w1_rows_ok|]. split; [exact w1_timed|].
  split; [reflexivity|]. split; [vm_compute; reflexivity|].
  split; [exact w1_timed_early|]. split; [vm_compute; reflexivity|].
  split; [lia|]. split; [exact w2_rows_ok|]. split; [exact w2_timed|].
  split; [reflexivity|]. qle.
Qed.

(* C15 on W2, row 1, with c = 1 below the reading 2. *)
Theorem C15_inhabited :
  1 <= 2 /\ rows 2 w2 = Some w2_rows
  /\ nth_error w2_rows 1 = Some (2, 2, None)
  /\ 1 <= reading (2, 2, None)
  /\ (* conclusion *) 1 <= after (2, 2, None).
Proof. repeat split; first [zle | vm_compute; reflexivity]. Qed.

(* C16 on W6: the released link is erased and the rows are the same; and on W1, where
   every link is credited and nothing is erased. *)
Theorem C16_inhabited :
  1 <= max_link /\ well_formed max_link w6
  /\ erase w6 = [Sample 0 None; Sample 0 None]
  /\ (* conclusion *) rows max_link (erase w6) = rows max_link w6
  /\ well_formed max_link w1 /\ erase w1 = w1
  /\ (* conclusion *) rows max_link (erase w1) = rows max_link w1.
Proof.
  split; [zle|]. split; [vm_compute; discriminate|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; discriminate|]. split; vm_compute; reflexivity.
Qed.

(* ---- Negative controls: histories the model rejects ------------------------------------ *)

(* No first sample. *)
Lemma control_no_first_sample : rows 2 [Issue 0 1] = None.
Proof. reflexivity. Qed.

(* A first sample with a credit. *)
Lemma control_first_sample_credits : rows 2 [Sample 0 (Some 0%nat)] = None.
Proof. reflexivity. Qed.

(* A credit of a link never issued. *)
Lemma control_credit_unissued : rows 2 [Sample 0 None; Sample 0 (Some 0%nat)] = None.
Proof. reflexivity. Qed.

(* A second credit of one link. *)
Lemma control_credit_twice :
  rows 2 [Sample 0 None; Issue 0 1; Sample 0 (Some 0%nat); Sample 0 (Some 0%nat)] = None.
Proof. reflexivity. Qed.

(* A credit after a release. *)
Lemma control_credit_after_release :
  rows 2 [Sample 0 None; Issue 0 1; Release 0; Sample 0 (Some 0%nat)] = None.
Proof. reflexivity. Qed.

(* A release of a link never issued, and a second release. *)
Lemma control_release_unissued : rows 2 [Sample 0 None; Release 0] = None.
Proof. reflexivity. Qed.

Lemma control_release_twice :
  rows 2 [Sample 0 None; Issue 0 1; Release 0; Release 0] = None.
Proof. reflexivity. Qed.

(* A reused id: while pending, after a credit, and after a release. *)
Lemma control_reused_id : rows 2 [Sample 0 None; Issue 0 1; Issue 0 1] = None.
Proof. reflexivity. Qed.

Lemma control_reused_id_after_credit :
  rows 2 [Sample 0 None; Issue 0 1; Sample 0 (Some 0%nat); Issue 0 1] = None.
Proof. reflexivity. Qed.

Lemma control_reused_id_after_release :
  rows 2 [Sample 0 None; Issue 0 1; Release 0; Issue 0 1] = None.
Proof. reflexivity. Qed.

(* A negative duration. *)
Lemma control_negative_duration : rows 2 [Sample 0 None; Issue 0 (-1)] = None.
Proof. reflexivity. Qed.

(* A duration of M + 1, at M = 2 and at the shipped limit; M itself is accepted. *)
Lemma control_over_limit : rows 2 [Sample 0 None; Issue 0 3] = None.
Proof. reflexivity. Qed.

Lemma control_over_shipped_limit :
  rows max_link [Sample 0 None; Issue 0 (max_link + 1)] = None
  /\ rows max_link [Sample 0 None; Issue 0 max_link] = Some [(0, 0, None)].
Proof. split; vm_compute; reflexivity. Qed.

(* ---- Negative controls: chains the model rejects --------------------------------------- *)

(* Read what `chained` asks of sleep 0 in a hypothesis. *)
Ltac sleep_zero H := specialize (H 0%nat); cbn in H; unfold issue_ok in H; cbn in H.

(* At M = 2, a 3 ms sleep cut as 2, 2: the second link is longer than what remains. *)
Lemma control_chain_overcut :
  well_formed 2 [Sample 0 None; Issue 0 2; Sample 0 (Some 0%nat); Issue 1 2]
  /\ ~ chained 2 one_sleep total_3
         [Sample 0 None; Issue 0 2; Sample 0 (Some 0%nat); Issue 1 2].
Proof.
  split; [vm_compute; discriminate|].
  intros [_ [_ H]]. sleep_zero H. lia.
Qed.

(* A sleep with two links pending at once. *)
Lemma control_chain_two_pending :
  well_formed 2 [Sample 0 None; Issue 0 1; Issue 1 1]
  /\ ~ chained 2 one_sleep total_3 [Sample 0 None; Issue 0 1; Issue 1 1].
Proof.
  split; [vm_compute; discriminate|].
  intros [_ [_ H]]. sleep_zero H.
  destruct H as [_ [[H _] _]]. discriminate H.
Qed.

(* A Millis 0 sleep with a 1 ms link. *)
Lemma control_chain_zero_sleep_long_link :
  well_formed 2 [Sample 0 None; Issue 0 1]
  /\ ~ chained 2 one_sleep total_0 [Sample 0 None; Issue 0 1].
Proof.
  split; [vm_compute; discriminate|].
  intros [_ [_ H]]. sleep_zero H.
  destruct H as [[_ [_ H]] _]. discriminate H.
Qed.

(* A further link after a 0 ms sleep was delivered. *)
Lemma control_chain_link_after_delivery :
  well_formed 2 [Sample 5 None; Issue 0 0; Sample 1 (Some 0%nat); Issue 1 0]
  /\ ~ chained 2 one_sleep total_0
         [Sample 5 None; Issue 0 0; Sample 1 (Some 0%nat); Issue 1 0].
Proof.
  split; [vm_compute; discriminate|].
  intros [_ [_ H]]. sleep_zero H.
  destruct H as [_ [_ [[_ [H _]] _]]]. specialize (H eq_refl). discriminate H.
Qed.

(* A link with no owning sleep. *)
Lemma control_chain_no_owner :
  ~ chained 2 (fun _ => None) total_3 [Sample 0 None; Issue 0 1].
Proof.
  intros [_ [H _]]. apply (H 0%nat 1); [|reflexivity]. right. left. reflexivity.
Qed.

(* A released sleep is never delivered and gets no further link. *)
Lemma control_chain_released :
  chained 2 one_sleep total_3 [Sample 0 None; Issue 0 2; Release 0]
  /\ (forall sl, sleep_of 2 one_sleep total_3 0 [Sample 0 None; Issue 0 2; Release 0]
                 = Some sl -> ~ delivered sl)
  /\ ~ chained 2 one_sleep total_3 [Sample 0 None; Issue 0 2; Release 0; Issue 1 1].
Proof.
  split.
  - split; [vm_compute; discriminate|]. split; [intros; discriminate|].
    intros sid; destruct sid; chain_tac.
  - split.
    + intros sl H. vm_compute in H. inversion H. subst. intros [H0 _]. discriminate H0.
    + intros [_ [_ H]]. sleep_zero H.
      destruct H as [_ [_ [[H _] _]]]. discriminate H.
Qed.
