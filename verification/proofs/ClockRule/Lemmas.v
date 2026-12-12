(* The clock rule (P-A): helper lemmas for the proofs in Statements.v.

   Nothing here states a new claim about the clock; every lemma is a step toward one of the
   approved statements. Standard library only, no axioms. Compiled between Defs.v and
   Statements.v.

   The central fact is rows_good_of: every row of a well-formed history satisfies row_ok,
   a local description of how that row's L follows from the row before it. C3 to C8, C11,
   C12a, C12, C13 and C15 are read off that description. *)

From Coq Require Import ZArith QArith Qround List Bool Lia Lqa.
From ClockRule Require Import Defs.
Import ListNotations.
Open Scope Z_scope.

(* ---- List helpers ---------------------------------------------------------------------- *)

Lemma nth_error_extend : forall {A} (l x : list A) j a,
  nth_error l j = Some a -> nth_error (l ++ x) j = Some a.
Proof.
  intros A l x j a H. rewrite nth_error_app1; [exact H|].
  apply nth_error_Some. rewrite H. discriminate.
Qed.

Lemma nth_error_snoc : forall {A} (l : list A) a,
  nth_error (l ++ [a]) (length l) = Some a.
Proof.
  intros A l a. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.

Lemma nth_error_lt : forall {A} (l : list A) j a,
  nth_error l j = Some a -> (j < length l)%nat.
Proof.
  intros A l j a H. apply nth_error_Some. rewrite H. discriminate.
Qed.

(* An index below an existing one exists too. *)
Lemma nth_error_below : forall {A} (l : list A) i j a,
  (i <= j)%nat -> nth_error l j = Some a -> exists b, nth_error l i = Some b.
Proof.
  intros A l i j a Hij H. apply nth_error_lt in H.
  destruct (nth_error l i) as [b|] eqn:E; [exists b; reflexivity|].
  apply nth_error_None in E. lia.
Qed.

Lemma firstn_snoc : forall {A} (l : list A) n a,
  nth_error l n = Some a -> firstn (S n) l = firstn n l ++ [a].
Proof.
  induction l as [|b l IH]; intros [|n] a H; simpl in *; try discriminate.
  - inversion H; reflexivity.
  - rewrite (IH n a H). reflexivity.
Qed.

Lemma in_firstn_nth : forall {A} (l : list A) n x,
  In x (firstn n l) -> exists j, (j < n)%nat /\ nth_error l j = Some x.
Proof.
  induction l as [|b l IH]; intros [|n] x H; simpl in H; try contradiction.
  destruct H as [H|H].
  - subst. exists 0%nat. split; [lia|reflexivity].
  - destruct (IH n x H) as (j & Hj & Hn). exists (S j). split; [lia|exact Hn].
Qed.

(* ---- The pending links ----------------------------------------------------------------- *)

Lemma find_link_in : forall id p k, find_link id p = Some k -> In (id, k) p.
Proof.
  induction p as [|[j k'] p IH]; simpl; intros k H; [discriminate|].
  destruct (Nat.eqb j id) eqn:E.
  - apply Nat.eqb_eq in E; subst. inversion H; subst. left; reflexivity.
  - right. apply IH. exact H.
Qed.

Lemma remove_link_in : forall id p x, In x (remove_link id p) -> In x p.
Proof.
  induction p as [|[j k'] p IH]; simpl; intros x H; [exact H|].
  destruct (Nat.eqb j id); [right; exact H|].
  destruct H as [H|H]; [left; exact H|right; apply IH; exact H].
Qed.

(* ---- row_ok: how each row's L follows from the row before ------------------------------ *)

(* Row 0 credits nothing and its L is its reading. Row S j's L is the max of row j's L,
   the reading and, for a credit, the link's deadline; the credited link was born at a row
   up to j, has 0 <= dur <= M, and its anchor is the L of the row it was born at. *)
Definition row_ok (M : Z) (rs : list row) (i : nat) (r : row) : Prop :=
  match i with
  | O => credit r = None /\ after r = reading r
  | S j => exists r', nth_error rs j = Some r' /\
      match credit r with
      | None => after r = Z.max (after r') (reading r)
      | Some k => after r = Z.max (Z.max (after r') (anchor k + dur k)) (reading r)
          /\ (born k <= j)%nat /\ 0 <= dur k <= M
          /\ exists rb, nth_error rs (born k) = Some rb /\ anchor k = after rb
      end
  end.

Definition rows_good (M : Z) (rs : list row) : Prop :=
  forall i r, nth_error rs i = Some r -> row_ok M rs i r.

(* row_ok only looks at earlier rows, so appending rows keeps it. *)
Lemma row_ok_extend : forall M rs x i r, row_ok M rs i r -> row_ok M (rs ++ x) i r.
Proof.
  intros M rs x [|j] r H; [exact H|].
  destruct H as [r' [Hr' Hc]]. exists r'.
  split; [apply nth_error_extend; exact Hr'|].
  destruct (credit r) as [k|]; [|exact Hc].
  destruct Hc as (Ha & Hb & Hd & rb & Hrb & Han).
  refine (conj Ha (conj Hb (conj Hd _))).
  exists rb. split; [apply nth_error_extend; exact Hrb|exact Han].
Qed.

Lemma rows_good_snoc : forall M rs r,
  rows_good M rs -> row_ok M (rs ++ [r]) (length rs) r -> rows_good M (rs ++ [r]).
Proof.
  intros M rs r Hg Hr i r0 Hi.
  destruct (Nat.lt_ge_cases i (length rs)) as [Hlt|Hge].
  - rewrite nth_error_app1 in Hi by exact Hlt. apply row_ok_extend, Hg, Hi.
  - rewrite nth_error_app2 in Hi by exact Hge.
    destruct (i - length rs)%nat as [|n] eqn:E; simpl in Hi.
    + inversion Hi; subst. replace i with (length rs) by lia. exact Hr.
    + destruct n; discriminate.
Qed.

(* What a pending link remembers, relative to the rows applied so far (n of them). *)
Definition link_fits (M : Z) (pre : list row) (n : nat) (k : link) : Prop :=
  (born k < n)%nat /\ 0 <= dur k <= M
  /\ exists rb, nth_error pre (born k) = Some rb /\ anchor k = after rb.

Lemma link_fits_extend : forall M pre x n k,
  link_fits M pre n k -> link_fits M (pre ++ x) (S n) k.
Proof.
  intros M pre x n k (Hb & Hd & rb & Hrb & Ha).
  refine (conj _ (conj Hd _)); [lia|].
  exists rb. split; [apply nth_error_extend; exact Hrb|exact Ha].
Qed.

(* The invariant of a run: the rows so far are good, one per applied sample, the last
   one's L is the state's L, and every pending link fits. *)
Definition run_inv (M : Z) (st : state) (pre : list row) : Prop :=
  rows_good M pre /\ length pre = count st
  /\ (exists rl, nth_error pre (pred (count st)) = Some rl /\ after rl = L st)
  /\ (forall id k, In (id, k) (pending st) -> link_fits M pre (count st) k).

Definition made_rows (made : option row) : list row :=
  match made with Some r => [r] | None => [] end.

(* A sample appends one row: the shared part of the two sample cases of run_step. *)
Lemma run_sample : forall M st pre s l c p,
  run_inv M st pre -> p = pending st \/ (forall x, In x p -> In x (pending st)) ->
  row_ok M (pre ++ [(s, l, c)]) (length pre) (s, l, c) ->
  run_inv M {| L := l; count := S (count st); pending := p; used := used st |}
    (pre ++ [(s, l, c)]).
Proof.
  intros M st pre s l c p (Hg & Hlen & _ & Hp) Hsub Hrow. simpl.
  refine (conj (rows_good_snoc _ _ _ Hg Hrow) (conj _ (conj _ _))).
  - rewrite length_app, Hlen. simpl. lia.
  - exists (s, l, c). rewrite <- Hlen. split; [apply nth_error_snoc|reflexivity].
  - intros id k Hin. apply link_fits_extend. apply (Hp id).
    destruct Hsub as [->|Hsub]; [exact Hin|apply Hsub, Hin].
Qed.

(* The run has applied at least one sample, so its count is a successor. *)
Lemma run_inv_count : forall M st pre,
  run_inv M st pre -> exists j rl, count st = S j /\ nth_error pre j = Some rl
    /\ after rl = L st.
Proof.
  intros M st pre (_ & Hlen & (rl & Hrl & Ha) & _).
  pose proof (nth_error_lt _ _ _ Hrl) as Hlt.
  destruct (count st) as [|j] eqn:E; [lia|].
  exists j, rl. simpl in Hrl. auto.
Qed.

Lemma run_step : forall M st pre e st' made,
  run_inv M st pre -> step_with anchored M st e = Some (st', made) ->
  run_inv M st' (pre ++ made_rows made).
Proof.
  intros M st pre e st' made Hinv Hs.
  destruct (run_inv_count _ _ _ Hinv) as (j & rl & Hc & Hrl & Ha).
  pose proof Hinv as (Hg & Hlen & _ & Hp).
  destruct e as [s [id|]|id d|id]; simpl in Hs.
  - (* a credit: the link found is pending, so it fits *)
    destruct (find_link id (pending st)) as [k|] eqn:Hf; [|discriminate].
    inversion Hs; subst; clear Hs. apply run_sample; [exact Hinv| |].
    { right. apply remove_link_in. }
    destruct (Hp id k (find_link_in _ _ _ Hf)) as (Hb & Hd & rb & Hrb & Han).
    rewrite Hlen, Hc. exists rl. simpl.
    split; [apply nth_error_extend; exact Hrl|].
    refine (conj _ (conj _ (conj Hd _))); [rewrite Ha; reflexivity|lia|].
    exists rb. split; [apply nth_error_extend; exact Hrb|exact Han].
  - inversion Hs; subst; clear Hs. apply run_sample; [exact Hinv|left; reflexivity|].
    rewrite Hlen, Hc. exists rl. simpl.
    split; [apply nth_error_extend; exact Hrl|rewrite Ha; reflexivity].
  - (* an issue: the new link is anchored at L, which is the last row's L *)
    destruct (negb (mem_id id (used st)) && (0 <=? d) && (d <=? M)) eqn:Hok;
      [|discriminate].
    apply andb_prop in Hok as [Hok Hm]. apply andb_prop in Hok as [_ H0].
    apply Z.leb_le in H0. apply Z.leb_le in Hm.
    inversion Hs; subst; clear Hs. simpl. rewrite app_nil_r.
    refine (conj Hg (conj Hlen (conj _ _))); [exists rl; rewrite Hc; auto|].
    intros id' k Hin. simpl in Hin. apply in_app_or in Hin as [Hin|Hin].
    + exact (Hp id' k Hin).
    + destruct Hin as [Hin|[]]. inversion Hin; subst. simpl.
      refine (conj _ (conj (conj H0 Hm) _)); [rewrite Hc; simpl; lia|].
      exists rl. rewrite Hc. simpl. auto.
  - destruct (find_link id (pending st)) as [k|]; [|discriminate].
    inversion Hs; subst; clear Hs. simpl. rewrite app_nil_r.
    refine (conj Hg (conj Hlen (conj _ _))); [exists rl; rewrite Hc; auto|].
    intros id' k' Hin. exact (Hp id' k' (remove_link_in _ _ _ Hin)).
Qed.

Lemma run_good : forall M h st pre rs, run_inv M st pre ->
  run_with anchored M st h = Some rs -> rows_good M (pre ++ rs).
Proof.
  induction h as [|e h IH]; simpl; intros st pre rs Hinv Hrun.
  - inversion Hrun; subst. rewrite app_nil_r. exact (proj1 Hinv).
  - destruct (step_with anchored M st e) as [[st' made]|] eqn:Hs; [|discriminate].
    destruct (run_with anchored M st' h) as [rs'|] eqn:Hr; [|discriminate].
    inversion Hrun; subst.
    pose proof (IH _ _ _ (run_step _ _ _ _ _ _ Hinv Hs) Hr) as G.
    rewrite <- app_assoc in G. destruct made; exact G.
Qed.

(* Every row of a well-formed history is good. *)
Lemma rows_good_of : forall M h rs, rows M h = Some rs -> rows_good M rs.
Proof.
  intros M [|e h] rs H; unfold rows, rows_with in H.
  - inversion H; subst. intros [|i] r Hi; discriminate.
  - destruct e as [s [id|]| |]; try discriminate.
    destruct (run_with anchored M (start s) h) as [rs'|] eqn:Hr; [|discriminate].
    inversion H; subst.
    apply (run_good M h (start s) [(s, s, None)] rs'); [|exact Hr].
    refine (conj _ (conj eq_refl (conj _ _))).
    + intros [|[|i]] r Hi; try discriminate. inversion Hi; subst. split; reflexivity.
    + exists (s, s, None). split; reflexivity.
    + intros id k [].
Qed.

(* ---- Facts read off good rows ---------------------------------------------------------- *)

Lemma reading_le_after : forall M rs i r,
  rows_good M rs -> nth_error rs i = Some r -> reading r <= after r.
Proof.
  intros M rs i r Hg Hi. specialize (Hg i r Hi).
  destruct i as [|j]; [destruct Hg as [_ ->]; lia|].
  destruct Hg as (r' & _ & Hc). destruct (credit r) as [k|].
  - destruct Hc as [-> _]. lia.
  - rewrite Hc. lia.
Qed.

Lemma after_step : forall M rs j r' r,
  rows_good M rs -> nth_error rs j = Some r' -> nth_error rs (S j) = Some r ->
  after r' <= after r.
Proof.
  intros M rs j r' r Hg Hj Hs. destruct (Hg _ _ Hs) as (r'' & Hr'' & Hc).
  rewrite Hj in Hr''. inversion Hr''; subst.
  destruct (credit r) as [k|]; [destruct Hc as [-> _]|rewrite Hc]; lia.
Qed.

(* L never decreases along good rows. *)
Lemma after_mono : forall M rs i j ri rj,
  rows_good M rs -> (i <= j)%nat ->
  nth_error rs i = Some ri -> nth_error rs j = Some rj -> after ri <= after rj.
Proof.
  intros M rs i j. revert i. induction j as [|j IH]; intros i ri rj Hg Hij Hi Hj.
  - assert (i = 0%nat) by lia. subst. rewrite Hi in Hj. inversion Hj; subst. lia.
  - destruct (Nat.eq_dec i (S j)) as [->|Hne].
    + rewrite Hi in Hj. inversion Hj; subst. lia.
    + destruct (nth_error_below rs j (S j) rj (Nat.le_succ_diag_r j) Hj) as [r' Hr'].
      pose proof (IH i ri r' Hg ltac:(lia) Hi Hr').
      pose proof (after_step M rs j r' rj Hg Hr' Hj). lia.
Qed.

(* A credited link's anchor is the L of an earlier row, and its duration is in range. *)
Lemma credited_link : forall M rs i r k,
  rows_good M rs -> nth_error rs i = Some r -> credit r = Some k ->
  exists j r', i = S j /\ nth_error rs j = Some r'
    /\ after r = Z.max (Z.max (after r') (anchor k + dur k)) (reading r)
    /\ (born k <= j)%nat /\ 0 <= dur k <= M
    /\ exists rb, nth_error rs (born k) = Some rb /\ anchor k = after rb.
Proof.
  intros M rs i r k Hg Hi Hk. specialize (Hg i r Hi). destruct i as [|j].
  - destruct Hg as [Hc _]. rewrite Hc in Hk. discriminate.
  - destruct Hg as (r' & Hr' & Hc). rewrite Hk in Hc. exists j, r'. auto.
Qed.

(* ---- The closed form (C3) -------------------------------------------------------------- *)

Lemma max_list_app : forall l m, l <> [] ->
  max_list (l ++ m) = fold_left Z.max m (max_list l).
Proof.
  intros [|x l] m H; [contradiction|]. simpl. apply fold_left_app.
Qed.

(* The largest of a non-empty list is one of its members. *)
Lemma max_list_in : forall l, l <> [] -> In (max_list l) l.
Proof.
  intros [|x xs] H; [contradiction|]. simpl. clear H. revert x.
  induction xs as [|y ys IH]; intros x; simpl; [left; reflexivity|].
  destruct (IH (Z.max x y)) as [E|E].
  - destruct (Z.max_spec x y) as [[_ M]|[_ M]]; rewrite <- E, M; simpl; auto.
  - right; right; exact E.
Qed.

Lemma shown_first : forall rs n, rs <> [] -> flat_map shown (firstn (S n) rs) <> [].
Proof.
  intros [|[[x y] c] rs] n H; [contradiction|]. simpl. discriminate.
Qed.

Lemma peak_succ : forall rs j r, nth_error rs (S j) = Some r ->
  peak rs (S j) = fold_left Z.max (shown r) (peak rs j).
Proof.
  intros rs j r H. unfold peak. rewrite (firstn_snoc rs (S j) r H).
  rewrite flat_map_app, max_list_app; [simpl; rewrite app_nil_r; reflexivity|].
  apply shown_first. intros E. subst. destruct j; discriminate.
Qed.

Lemma closed_form : forall M rs i r,
  rows_good M rs -> nth_error rs i = Some r -> after r = peak rs i.
Proof.
  intros M rs i. induction i as [|j IH]; intros r Hg Hi.
  - destruct (Hg 0%nat r Hi) as [Hc Ha]. destruct rs as [|r0 rs]; [discriminate|].
    simpl in Hi. inversion Hi; subst. unfold peak. simpl. unfold shown.
    rewrite Hc. simpl. exact Ha.
  - destruct (Hg (S j) r Hi) as (r' & Hr' & Hc). rewrite (peak_succ rs j r Hi).
    rewrite <- (IH r' Hg Hr'). unfold shown.
    destruct (credit r) as [k|]; simpl; [destruct Hc as [-> _]|rewrite Hc]; lia.
Qed.

(* Some row up to i shows exactly L_i: as its reading or as its credited deadline. *)
Lemma peak_witness : forall M rs i r,
  rows_good M rs -> nth_error rs i = Some r ->
  exists j rj, (j <= i)%nat /\ nth_error rs j = Some rj
    /\ (after r = reading rj \/ exists k, credit rj = Some k /\ after r = anchor k + dur k).
Proof.
  intros M rs i r Hg Hi. rewrite (closed_form M rs i r Hg Hi). unfold peak.
  assert (Hne : flat_map shown (firstn (S i) rs) <> []).
  { apply shown_first. intros E; subst; destruct i; discriminate. }
  apply max_list_in, in_flat_map in Hne as (rj & Hin & Hv).
  apply in_firstn_nth in Hin as (j & Hj & Hrj).
  exists j, rj. split; [lia|]. split; [exact Hrj|].
  unfold shown in Hv. destruct Hv as [Hv|Hv]; [left; auto|right].
  destruct (credit rj) as [k|]; [|contradiction].
  destruct Hv as [Hv|[]]. exists k. auto.
Qed.

(* ---- Prefixes (C1) --------------------------------------------------------------------- *)

(* A run over h1 ++ h2 first runs h1: its rows begin with the rows of h1. *)
Lemma run_prefix : forall cr M h1 h2 st rs,
  run_with cr M st (h1 ++ h2) = Some rs ->
  exists rs1 rs2, run_with cr M st h1 = Some rs1 /\ rs = rs1 ++ rs2.
Proof.
  induction h1 as [|e h1 IH]; simpl; intros h2 st rs H.
  - exists [], rs. auto.
  - destruct (step_with cr M st e) as [[st' made]|]; [|discriminate].
    destruct (run_with cr M st' (h1 ++ h2)) as [rs'|] eqn:E; [|discriminate].
    destruct (IH h2 st' rs' E) as (rs1 & rs2 & -> & ->).
    inversion H; subst.
    destruct made as [r|]; do 2 eexists; split; reflexivity.
Qed.

(* ---- Credit depth (C13, C14) ----------------------------------------------------------- *)

(* What depth_upto appends for one row, given the depths before it. *)
Definition own_depth (done : list nat) (r : row) : nat :=
  match credit r with
  | Some k => (nth (born k) done 0 + (if (0 <? dur k)%Z then 1 else 0))%nat
  | None => 0%nat
  end.

Lemma depth_upto_app : forall rs1 rs2 done,
  depth_upto (rs1 ++ rs2) done = depth_upto rs2 (depth_upto rs1 done).
Proof.
  induction rs1 as [|r rs1 IH]; intros rs2 done; simpl; [reflexivity|apply IH].
Qed.

Lemma depth_upto_extends : forall rs done,
  exists x, depth_upto rs done = done ++ x /\ length x = length rs.
Proof.
  induction rs as [|r rs IH]; intros done; simpl; [exists []; rewrite app_nil_r; auto|].
  destruct (IH (done ++ [Nat.max (last done 0%nat) (own_depth done r)])) as (x & E & Hl).
  unfold own_depth in E. rewrite E, <- app_assoc.
  exists (Nat.max (last done 0%nat) (own_depth done r) :: x). simpl. auto.
Qed.

Lemma last_nth : forall (l : list nat), last l 0%nat = nth (pred (length l)) l 0%nat.
Proof.
  induction l as [|x [|y t] IH]; [reflexivity|reflexivity|].
  change (last (x :: y :: t) 0%nat) with (last (y :: t) 0%nat). rewrite IH. reflexivity.
Qed.

(* The depths before row n form a list D, and row n's depth is computed from D. *)
Lemma depth_at : forall rs n r, nth_error rs n = Some r ->
  exists D, length D = n /\ (forall m, (m < n)%nat -> depth rs m = nth m D 0%nat)
    /\ depth rs n = Nat.max (last D 0%nat) (own_depth D r).
Proof.
  intros rs n r H. destruct (nth_error_split rs n H) as (l1 & l2 & -> & Hl).
  set (D := depth_upto l1 []).
  destruct (depth_upto_extends l1 []) as (x & Ex & Hx). fold D in Ex.
  assert (HD : length D = n) by (rewrite Ex; simpl; lia).
  set (v := Nat.max (last D 0%nat) (own_depth D r)).
  destruct (depth_upto_extends l2 (D ++ [v])) as (y & Ey & _).
  assert (E : depth_upto (l1 ++ r :: l2) [] = D ++ v :: y).
  { rewrite depth_upto_app. simpl. fold D.
    change (depth_upto l2 (D ++ [v]) = D ++ v :: y).
    rewrite Ey, <- app_assoc. reflexivity. }
  exists D. unfold depth. rewrite E. split; [exact HD|split].
  - intros m Hm. apply app_nth1. lia.
  - rewrite app_nth2 by lia. rewrite HD, Nat.sub_diag. reflexivity.
Qed.

Lemma depth_zero : forall M rs r,
  rows_good M rs -> nth_error rs 0 = Some r -> depth rs 0 = 0%nat.
Proof.
  intros M rs r Hg H. destruct (Hg 0%nat r H) as [Hc _].
  destruct (depth_at rs 0 r H) as (D & HD & _ & ->).
  destruct D; [|discriminate]. unfold own_depth. rewrite Hc. reflexivity.
Qed.

(* Row S m's depth: the depth before it, or one more than the depth at its link's birth. *)
Lemma depth_succ : forall M rs m r,
  rows_good M rs -> nth_error rs (S m) = Some r ->
  depth rs (S m) = Nat.max (depth rs m)
    (match credit r with
     | Some k => depth rs (born k) + (if (0 <? dur k)%Z then 1 else 0)
     | None => 0 end)%nat.
Proof.
  intros M rs m r Hg H. destruct (depth_at rs (S m) r H) as (D & HD & Hb & ->).
  rewrite last_nth, HD. simpl pred. rewrite <- (Hb m) by lia. f_equal.
  unfold own_depth. destruct (credit r) as [k|] eqn:Hk; [|reflexivity].
  (* the link was born at a row up to m, so D already holds its depth *)
  destruct (credited_link M rs (S m) r k Hg H Hk) as (j & _ & Hj & _ & _ & Hb' & _).
  injection Hj as <-. rewrite (Hb (born k)) by lia. reflexivity.
Qed.

(* ---- The true-time bound (C13) --------------------------------------------------------- *)

Definition qdepth (rs : list row) (i : nat) : Q := inject_Z (Z.of_nat (depth rs i)).

Lemma inject_le : forall a b, a <= b -> (inject_Z a <= inject_Z b)%Q.
Proof. intros a b H. rewrite <- Zle_Qle. exact H. Qed.

Lemma qmax_le : forall a b x,
  (inject_Z a <= x)%Q -> (inject_Z b <= x)%Q -> (inject_Z (Z.max a b) <= x)%Q.
Proof.
  intros a b x Ha Hb. destruct (Z.max_spec a b) as [[_ ->]|[_ ->]]; assumption.
Qed.

(* lead times a depth grows with the depth. *)
Lemma lead_mono : forall lead a b, (0 <= lead)%Q -> (a <= b)%nat ->
  (lead * inject_Z (Z.of_nat a) <= lead * inject_Z (Z.of_nat b))%Q.
Proof.
  intros lead a b H0 Hab. rewrite (Qmult_comm lead), (Qmult_comm lead).
  apply Qmult_le_compat_r; [apply inject_le; lia|exact H0].
Qed.

Lemma lead_nonneg : forall lead a, (0 <= lead)%Q ->
  (0 <= lead * inject_Z (Z.of_nat a))%Q.
Proof.
  intros lead a H0. pose proof (lead_mono lead 0 a H0 (Nat.le_0_l a)) as H.
  simpl in H. rewrite Qmult_0_r in H. exact H.
Qed.

Lemma T_mono : forall (T : nat -> Q), (forall i, T i <= T (S i))%Q ->
  forall i j, (i <= j)%nat -> (T i <= T j)%Q.
Proof.
  intros T H2 i j Hij. induction Hij as [|j _ IH]; [apply Qle_refl|].
  apply (Qle_trans _ _ _ IH (H2 j)).
Qed.

(* The bound at row i, abbreviated. *)
Definition bound (rs : list row) (T : nat -> Q) (E lead : Q) (i : nat) : Q :=
  (T i + E + lead * qdepth rs i)%Q.

(* A reading is within the bound of its own row (H1, and lead * depth >= 0). *)
Lemma reading_bound : forall rs T E lead i r, timed rs T E lead ->
  nth_error rs i = Some r -> (inject_Z (reading r) <= bound rs T E lead i)%Q.
Proof.
  intros rs T E lead i r Ht Hi. unfold bound, qdepth.
  pose proof (timed_H1 _ _ _ _ Ht i r Hi).
  pose proof (lead_nonneg lead (depth rs i) (timed_H0 _ _ _ _ Ht)). lra.
Qed.

(* The bound does not decrease from row m to row S m. *)
Lemma bound_step : forall M rs T E lead m r, rows_good M rs -> timed rs T E lead ->
  nth_error rs (S m) = Some r ->
  (bound rs T E lead m <= bound rs T E lead (S m))%Q.
Proof.
  intros M rs T E lead m r Hg Ht Hs. unfold bound, qdepth.
  rewrite (depth_succ M rs m r Hg Hs).
  pose proof (timed_H2 _ _ _ _ Ht m).
  pose proof (lead_mono lead _ _ (timed_H0 _ _ _ _ Ht) (Nat.le_max_l (depth rs m)
    (match credit r with Some k => depth rs (born k) + (if (0 <? dur k)%Z then 1 else 0)
     | None => 0 end)%nat)). lra.
Qed.

(* A positive credit's deadline is within the bound: its anchor is within the bound at the
   link's birth (the induction hypothesis), H3 says at least dur - lead of true time has
   passed since then, and the depth grew by one to pay for the lead. *)
Lemma deadline_bound : forall M rs T E lead m r k rb,
  rows_good M rs -> timed rs T E lead ->
  nth_error rs (S m) = Some r -> credit r = Some k -> 0 < dur k ->
  (born k <= m)%nat -> anchor k = after rb ->
  (inject_Z (after rb) <= bound rs T E lead (born k))%Q ->
  (inject_Z (anchor k + dur k) <= bound rs T E lead (S m))%Q.
Proof.
  intros M rs T E lead m r k rb Hg Ht Hs Hk Hd Hb Han IH.
  pose proof (timed_H3 _ _ _ _ Ht (S m) r k Hs Hk Hd) as H3.
  assert (Hdep : (depth rs (born k) + 1 <= depth rs (S m))%nat).
  { rewrite (depth_succ M rs m r Hg Hs), Hk.
    replace (0 <? dur k) with true by (symmetry; apply Z.ltb_lt; exact Hd). lia. }
  pose proof (lead_mono lead _ _ (timed_H0 _ _ _ _ Ht) Hdep) as Hl.
  rewrite Nat2Z.inj_add, inject_Z_plus, Qmult_plus_distr_r in Hl.
  change (inject_Z (Z.of_nat 1)) with 1%Q in Hl.
  unfold bound, qdepth in *. rewrite inject_Z_plus, Han. lra.
Qed.

(* C13's bound for every row below N, by induction on N. *)
Lemma timed_bound_below : forall M rs T E lead, rows_good M rs -> timed rs T E lead ->
  forall N i r, (i < N)%nat -> nth_error rs i = Some r ->
  (inject_Z (after r) <= bound rs T E lead i)%Q.
Proof.
  intros M rs T E lead Hg Ht N. induction N as [|N IH]; intros i r Hi Hr; [lia|].
  pose proof (reading_bound rs T E lead i r Ht Hr) as Hread.
  destruct i as [|m].
  - destruct (Hg 0%nat r Hr) as [_ ->]. exact Hread.
  - destruct (Hg (S m) r Hr) as (r' & Hr' & Hc).
    (* the previous row's L is within its bound, which is within this one *)
    pose proof (Qle_trans _ _ _ (IH m r' ltac:(lia) Hr')
      (bound_step M rs T E lead m r Hg Ht Hr)) as Hprev.
    destruct (credit r) as [k|] eqn:Hk; [|rewrite Hc; apply qmax_le; assumption].
    destruct Hc as (-> & Hb & _ & rb & Hrb & Han).
    apply qmax_le; [apply qmax_le; [exact Hprev|]|exact Hread].
    destruct (Z.lt_ge_cases 0 (dur k)) as [Hd|Hd].
    + exact (deadline_bound M rs T E lead m r k rb Hg Ht Hr Hk Hd Hb Han
        (IH (born k) rb ltac:(lia) Hrb)).
    + (* a 0 ms link: its deadline is its anchor, an earlier L *)
      pose proof (after_mono M rs (born k) m rb r' Hg Hb Hrb Hr') as Hle.
      destruct (Hg (S m) r Hr) as (r2 & _ & Hc2). rewrite Hk in Hc2.
      destruct Hc2 as (_ & _ & Hd2 & _).
      apply (Qle_trans _ (inject_Z (after r'))); [apply inject_le; lia|exact Hprev].
Qed.

(* ---- Depth is at most the credit count (C14) ------------------------------------------- *)

Lemma filter_firstn_succ : forall {A} (f : A -> bool) l n,
  (length (filter f (firstn n l)) <= length (filter f (firstn (S n) l)))%nat.
Proof.
  intros A f l. induction l as [|b l IH]; intros n.
  - rewrite !firstn_nil. apply Nat.le_refl.
  - destruct n as [|n]; [apply Nat.le_0_l|].
    rewrite !firstn_cons. cbn [filter].
    destruct (f b); [cbn [length]; specialize (IH n); lia|apply IH].
Qed.

Lemma credits_mono : forall rs i j, (i <= j)%nat -> (credits rs i <= credits rs j)%nat.
Proof.
  intros rs i j Hij. induction Hij as [|j _ IH]; [lia|].
  pose proof (filter_firstn_succ positive_credit rs (S j)). unfold credits in *. lia.
Qed.

Lemma credits_succ : forall rs m r, nth_error rs (S m) = Some r ->
  credits rs (S m) = (credits rs m + (if positive_credit r then 1 else 0))%nat.
Proof.
  intros rs m r H. unfold credits. rewrite (firstn_snoc rs (S m) r H).
  rewrite filter_app, length_app. simpl. destruct (positive_credit r); reflexivity.
Qed.

Lemma depth_le_credits_below : forall M rs, rows_good M rs ->
  forall N i r, (i < N)%nat -> nth_error rs i = Some r -> (depth rs i <= credits rs i)%nat.
Proof.
  intros M rs Hg N. induction N as [|N IH]; intros i r Hi Hr; [lia|].
  destruct i as [|m]; [rewrite (depth_zero M rs r Hg Hr); lia|].
  destruct (nth_error_below rs m (S m) r (Nat.le_succ_diag_r m) Hr) as [r' Hr'].
  rewrite (depth_succ M rs m r Hg Hr), (credits_succ rs m r Hr).
  pose proof (IH m r' ltac:(lia) Hr').
  apply Nat.max_lub; [lia|].
  unfold positive_credit. destruct (credit r) as [k|] eqn:Hk; [|lia].
  (* depth at the link's birth is at most the credits up to there, hence up to m *)
  destruct (Hg (S m) r Hr) as (r2 & _ & Hc). rewrite Hk in Hc.
  destruct Hc as (_ & Hb & _ & rb & Hrb & _).
  pose proof (IH (born k) rb ltac:(lia) Hrb).
  pose proof (credits_mono rs (born k) m Hb). lia.
Qed.

(* ---- Erasure (C16) --------------------------------------------------------------------- *)

Definition kept (C : list nat) (p : nat * link) : bool := mem_id (fst p) C.

Lemma mem_id_in : forall id ids, mem_id id ids = true <-> In id ids.
Proof.
  intros id ids. unfold mem_id. rewrite existsb_exists. split.
  - intros (x & Hx & E). apply Nat.eqb_eq in E. subst. exact Hx.
  - intros H. exists id. split; [exact H|apply Nat.eqb_refl].
Qed.

Lemma find_link_kept : forall C id p, mem_id id C = true ->
  find_link id (filter (kept C) p) = find_link id p.
Proof.
  intros C id p Hm. induction p as [|[j k] p IH]; simpl; [reflexivity|].
  unfold kept at 1. simpl. destruct (Nat.eqb j id) eqn:E.
  - apply Nat.eqb_eq in E. subst. rewrite Hm. simpl. rewrite Nat.eqb_refl. reflexivity.
  - destruct (mem_id j C); simpl; [rewrite E|]; exact IH.
Qed.

(* A list with no entry for id is left alone by remove_link. *)
Lemma remove_link_absent : forall id p,
  (forall x, In x p -> fst x <> id) -> remove_link id p = p.
Proof.
  intros id p H. induction p as [|[j k] p IH]; simpl; [reflexivity|].
  destruct (Nat.eqb j id) eqn:E.
  - apply Nat.eqb_eq in E. exfalso. apply (H (j, k)); [left; reflexivity|exact E].
  - rewrite IH; [reflexivity|]. intros x Hx. apply H. right. exact Hx.
Qed.

Lemma remove_link_filter : forall C id p,
  remove_link id (filter (kept C) p) = filter (kept C) (remove_link id p).
Proof.
  intros C id p. induction p as [|[j k] p IH]; [reflexivity|].
  change (filter (kept C) ((j, k) :: p)) with
    (if mem_id j C then (j, k) :: filter (kept C) p else filter (kept C) p).
  cbn [remove_link]. destruct (Nat.eqb j id) eqn:E.
  - apply Nat.eqb_eq in E. subst. destruct (mem_id id C) eqn:Hm.
    + cbn [remove_link]. rewrite Nat.eqb_refl. reflexivity.
    + (* id is not kept, so the filtered list has no entry for it *)
      apply remove_link_absent. intros [j' k'] Hx. apply filter_In in Hx as [_ Hx].
      unfold kept in Hx. simpl in *. intros E'. subst. congruence.
  - change (filter (kept C) ((j, k) :: remove_link id p)) with
      (if mem_id j C then (j, k) :: filter (kept C) (remove_link id p)
       else filter (kept C) (remove_link id p)).
    destruct (mem_id j C); [cbn [remove_link]; rewrite E; f_equal|]; exact IH.
Qed.

Lemma filter_removed : forall C id p, mem_id id C = false ->
  filter (kept C) (remove_link id p) = filter (kept C) p.
Proof.
  intros C id p Hm. induction p as [|[j k] p IH]; simpl; [reflexivity|].
  destruct (Nat.eqb j id) eqn:E.
  - apply Nat.eqb_eq in E. subst. unfold kept at 2. simpl. rewrite Hm. reflexivity.
  - simpl. destruct (kept C (j, k)); [f_equal|]; exact IH.
Qed.

(* The erased run's state: the same L and count, the pending links restricted to the kept
   ids, and no more ids used. *)
Definition erase_rel (C : list nat) (st st' : state) : Prop :=
  L st' = L st /\ count st' = count st /\ pending st' = filter (kept C) (pending st)
  /\ (forall x, In x (used st') -> In x (used st)).

Lemma mem_id_sub : forall id u u', (forall x, In x u' -> In x u) ->
  mem_id id u = false -> mem_id id u' = false.
Proof.
  intros id u u' Hs H. destruct (mem_id id u') eqn:E; [|reflexivity].
  apply mem_id_in, Hs, mem_id_in in E. congruence.
Qed.

Lemma filter_snoc_kept : forall C p id k, mem_id id C = true ->
  filter (kept C) (p ++ [(id, k)]) = filter (kept C) p ++ [(id, k)].
Proof.
  intros C p id k H. rewrite filter_app. cbn [filter].
  change (kept C (id, k)) with (mem_id id C). rewrite H. reflexivity.
Qed.

Lemma filter_snoc_dropped : forall C p id k, mem_id id C = false ->
  filter (kept C) (p ++ [(id, k)]) = filter (kept C) p.
Proof.
  intros C p id k H. rewrite filter_app. cbn [filter].
  change (kept C (id, k)) with (mem_id id C). rewrite H, app_nil_r. reflexivity.
Qed.

(* A kept event steps the erased state alike, with the same row. *)
Lemma erase_step_kept : forall C M st st' e st1 made,
  erase_rel C st st' -> keeps C e = true ->
  (forall s id, e = Sample s (Some id) -> mem_id id C = true) ->
  step_with anchored M st e = Some (st1, made) ->
  exists st1', step_with anchored M st' e = Some (st1', made) /\ erase_rel C st1 st1'.
Proof.
  intros C M [l c p u] [l' c' p' u'] e st1 made (HL & Hc & Hp & Hu) Hk Hcr Hs.
  simpl in *. subst l' c' p'.
  destruct e as [s [id|]|id d|id]; simpl in Hs |- *.
  - rewrite find_link_kept by (apply (Hcr s id); reflexivity).
    destruct (find_link id p); [|discriminate]. inversion Hs; subst.
    eexists; split; [reflexivity|]. repeat split; simpl; auto.
    apply remove_link_filter.
  - inversion Hs; subst. eexists; split; [reflexivity|]. repeat split; simpl; auto.
  - destruct (negb (mem_id id u) && (0 <=? d) && (d <=? M)) eqn:Hok; [|discriminate].
    apply andb_prop in Hok as [Hok Hm]. apply andb_prop in Hok as [Hf H0].
    apply negb_true_iff in Hf. rewrite (mem_id_sub id u u' Hu Hf), H0, Hm. simpl.
    inversion Hs; subst. eexists; split; [reflexivity|].
    repeat split; simpl; auto; [symmetry; apply filter_snoc_kept; exact Hk|].
    intros x [Hx|Hx]; [left; exact Hx|right; apply Hu, Hx].
  - rewrite find_link_kept by exact Hk.
    destruct (find_link id p); [|discriminate]. inversion Hs; subst.
    eexists; split; [reflexivity|]. repeat split; simpl; auto.
    apply remove_link_filter.
Qed.

(* A dropped event (an issue or release of a never-credited link) makes no row, and the
   erased state, which skips it, stays related. *)
Lemma erase_step_dropped : forall C M st st' e st1 made,
  erase_rel C st st' -> keeps C e = false ->
  step_with anchored M st e = Some (st1, made) ->
  made = None /\ erase_rel C st1 st'.
Proof.
  intros C M [l c p u] st' e st1 made (HL & Hc & Hp & Hu) Hk Hs. simpl in *.
  destruct e as [s cr|id d|id]; simpl in Hk, Hs; [discriminate| |].
  - destruct (negb (mem_id id u) && (0 <=? d) && (d <=? M)); [|discriminate].
    inversion Hs; subst. split; [reflexivity|].
    refine (conj eq_refl (conj eq_refl (conj _ _))); simpl.
    + rewrite filter_snoc_dropped by exact Hk. exact Hp.
    + intros x Hx. right. apply Hu, Hx.
  - destruct (find_link id p); [|discriminate]. inversion Hs; subst.
    split; [reflexivity|]. refine (conj eq_refl (conj eq_refl (conj _ Hu))). simpl.
    rewrite filter_removed by exact Hk. exact Hp.
Qed.

Lemma erase_run : forall C M h st st' rs, erase_rel C st st' ->
  (forall s id, In (Sample s (Some id)) h -> mem_id id C = true) ->
  run_with anchored M st h = Some rs ->
  run_with anchored M st' (filter (keeps C) h) = Some rs.
Proof.
  intros C M h. induction h as [|e h IH]; intros st st' rs Hrel Hcr Hrun; simpl in *;
    [exact Hrun|].
  destruct (step_with anchored M st e) as [[st1 made]|] eqn:Hs; [|discriminate].
  destruct (run_with anchored M st1 h) as [rs1|] eqn:Hr; [|discriminate].
  assert (Hcr' : forall s id, In (Sample s (Some id)) h -> mem_id id C = true)
    by (intros s id Hin; apply (Hcr s id); right; exact Hin).
  destruct (keeps C e) eqn:Hk.
  - destruct (erase_step_kept C M st st' e st1 made Hrel Hk
      (fun s id E => Hcr s id (or_introl E)) Hs) as (st1' & Hs' & Hrel').
    simpl. rewrite Hs', (IH st1 st1' rs1 Hrel' Hcr' Hr). exact Hrun.
  - destruct (erase_step_dropped C M st st' e st1 made Hrel Hk Hs) as [-> Hrel'].
    rewrite (IH st1 st' rs1 Hrel' Hcr' Hr). exact Hrun.
Qed.

(* ---- Chains (C9, C10) ------------------------------------------------------------------ *)

Definition sumZ (l : list Z) : Z := fold_right Z.add 0 l.

Lemma sumZ_snoc : forall l c, sumZ (l ++ [c]) = sumZ l + c.
Proof. intros l c. induction l as [|x l IH]; simpl in *; lia. Qed.

(* Pending ids are distinct and already used. Step keeps both, because issued ids are
   fresh. *)
Definition clock_ok (st : state) : Prop :=
  NoDup (map fst (pending st))
  /\ (forall id, In id (map fst (pending st)) -> In id (used st)).

Lemma NoDup_snoc : forall {A} (l : list A) x, NoDup l -> ~ In x l -> NoDup (l ++ [x]).
Proof.
  intros A l x Hn Hx. induction Hn as [|a l Ha Hn IH]; simpl; [repeat constructor; auto|].
  constructor; [|apply IH; intros H; apply Hx; right; exact H].
  intros H. apply in_app_or in H as [H|[H|[]]]; [contradiction|].
  apply Hx. left. symmetry. exact H.
Qed.

Lemma in_map_remove : forall id p x,
  In x (map fst (remove_link id p)) -> In x (map fst p).
Proof.
  intros id p x H. apply in_map_iff in H as ([j k] & <- & H).
  apply in_map_iff. exists (j, k). split; [reflexivity|apply (remove_link_in id), H].
Qed.

Lemma remove_link_nodup : forall id p, NoDup (map fst p) ->
  NoDup (map fst (remove_link id p)) /\ (forall j k, In (j, k) (remove_link id p) -> j <> id).
Proof.
  intros id p. induction p as [|[j0 k0] p IH]; simpl; intros Hn; [split; [constructor|auto]|].
  inversion Hn as [|? ? Hj0 Hp]; subst.
  destruct (Nat.eqb j0 id) eqn:E.
  - apply Nat.eqb_eq in E. subst. split; [exact Hp|].
    intros j k Hin <-. apply Hj0. apply in_map_iff. exists (j, k). auto.
  - destruct (IH Hp) as [Hn' Hne]. split.
    + simpl. constructor; [|exact Hn']. intros H. apply Hj0, (in_map_remove id), H.
    + intros j k [H|H]; [inversion H; subst; apply Nat.eqb_neq, E|exact (Hne j k H)].
Qed.

Lemma clock_step : forall M st e st' made, clock_ok st ->
  step M st e = Some (st', made) -> clock_ok st' /\ L st <= L st'.
Proof.
  intros M st e st' made [Hn Hu] Hs. unfold step in Hs.
  destruct e as [s [id|]|id d|id]; simpl in Hs.
  - destruct (find_link id (pending st)) as [k|]; [|discriminate].
    inversion Hs; subst. simpl. destruct (remove_link_nodup id _ Hn) as [Hn' _].
    unfold anchored. split; [split; [exact Hn'|]|lia].
    intros j Hj. apply Hu, (in_map_remove id), Hj.
  - inversion Hs; subst. simpl. split; [split; auto|lia].
  - destruct (negb (mem_id id (used st)) && (0 <=? d) && (d <=? M)) eqn:Hok;
      [|discriminate].
    apply andb_prop in Hok as [Hok _]. apply andb_prop in Hok as [Hf _].
    apply negb_true_iff in Hf. inversion Hs; subst. simpl.
    split; [|lia]. unfold clock_ok. simpl. rewrite map_app. simpl. split.
    + (* the issued id is fresh, so it is not pending *)
      apply NoDup_snoc; [exact Hn|]. intros H. apply Hu, mem_id_in in H. congruence.
    + intros j Hj. apply in_app_or in Hj as [Hj|[<-|[]]]; [right; apply Hu, Hj|left; auto].
  - destruct (find_link id (pending st)); [|discriminate].
    inversion Hs; subst. simpl. destruct (remove_link_nodup id _ Hn) as [Hn' _].
    split; [split; [exact Hn'|]|lia].
    intros j Hj. apply Hu, (in_map_remove id), Hj.
Qed.

(* What a sleep's total says about its remaining time and its credited lengths: a Forever
   sleep stays Forever; a finite one has remaining = total - sum, and once it has a credit
   every length is in [1, M] (total > 0), or the one length is 0 (total 0). *)
Definition total_ok (M : Z) (sl : sleep) : Prop :=
  match total sl with
  | Forever => remaining sl = Forever
  | Millis d0 => remaining sl = Millis (d0 - sumZ (credited sl))
      /\ (credited sl = [] \/ (0 <= d0 - sumZ (credited sl)
          /\ ((0 < d0 /\ Forall (fun c => 1 <= c <= M) (credited sl))
              \/ (d0 = 0 /\ credited sl = [0]))))
  end.

(* Crediting a link that fits the remaining time keeps total_ok. *)
Lemma total_ok_credit : forall M sl c fa cur,
  total_ok M sl -> link_ok M (remaining sl) c ->
  (remaining sl = Millis 0 -> credited sl = []) ->
  total_ok M {| total := total sl; remaining := less (remaining sl) c;
                first_anchor := fa; credited := credited sl ++ [c]; current := cur |}.
Proof.
  intros M [t rem fa0 cr cu] c fa cur Ht Hl Hz. unfold total_ok in *. simpl in *.
  destruct t as [d0|]; [|rewrite Ht; reflexivity].
  destruct Ht as [-> Hd]. simpl. rewrite sumZ_snoc. split; [f_equal; lia|right].
  unfold link_ok in Hl. destruct (d0 - sumZ cr) as [|p|p] eqn:Er.
  - (* the 0 ms sleep's single link *)
    specialize (Hz eq_refl). subst cr c. simpl in *. split; [lia|right; split; [lia|auto]].
  - split; [lia|left].
    destruct Hd as [->|(_ & [[Hpos Hf]|[-> ->]])]; simpl in *.
    + split; [lia|]. constructor; [lia|constructor].
    + split; [exact Hpos|]. apply Forall_app. split; [exact Hf|constructor; [lia|constructor]].
    + discriminate.
  - lia.
Qed.

(* Every pending link of the sleep is its current link, fits what remains, and is anchored
   no earlier than first_anchor plus what has been credited. *)
Definition owned_ok (M : Z) (owner : nat -> option nat) (sid : nat) (st : state)
  (sl : sleep) : Prop :=
  forall id k, In (id, k) (pending st) -> owns owner sid id = true ->
    current sl = Some id /\ link_ok M (remaining sl) (dur k)
    /\ (remaining sl = Millis 0 -> credited sl = [])
    /\ first_anchor sl + sumZ (credited sl) <= anchor k.

(* The chain invariant. Its last part is the one C10 needs: once a link is credited, L is
   at least first_anchor plus the credited lengths. *)
Definition chain_inv (M : Z) (owner : nat -> option nat) (sid : nat) (st : state)
  (sl : sleep) : Prop :=
  clock_ok st /\ total_ok M sl /\ owned_ok M owner sid st sl
  /\ (credited sl <> [] -> first_anchor sl + sumZ (credited sl) <= L st).

Lemma chain_step_credit : forall M owner sid st sl s id st' made,
  chain_inv M owner sid st sl -> step M st (Sample s (Some id)) = Some (st', made) ->
  chain_inv M owner sid st' (sleep_step owner sid st sl (Sample s (Some id))).
Proof.
  intros M owner sid st sl s id st' made (Hc & Ht & Ho & Hj) Hs.
  destruct (clock_step M st _ st' made Hc Hs) as [Hc' HL].
  unfold step in Hs. simpl in Hs |- *.
  destruct (find_link id (pending st)) as [k|] eqn:Hf; [|discriminate].
  inversion Hs; subst; clear Hs.
  destruct (owns owner sid id) eqn:Hown.
  - (* the sleep's own link: its credit moves remaining and the chain's progress *)
    destruct (Ho id k (find_link_in _ _ _ Hf) Hown) as (Hcur & Hl & Hz & Ha).
    refine (conj Hc' (conj (total_ok_credit M sl _ _ _ Ht Hl Hz) (conj _ _))).
    + intros j k' Hin Hj'. simpl.
      destruct (Ho j k' (remove_link_in _ _ _ Hin) Hj') as [Hcj _].
      rewrite Hcur in Hcj. injection Hcj as ->.
      destruct (remove_link_nodup j _ (proj1 Hc)) as [_ Hne].
      exfalso. exact (Hne j k' Hin eq_refl).
    + intros _. simpl. rewrite sumZ_snoc. unfold anchored. lia.
  - refine (conj Hc' (conj Ht (conj _ _))).
    + intros j k' Hin Hj'. exact (Ho j k' (remove_link_in _ _ _ Hin) Hj').
    + intros Hne. pose proof (Hj Hne). lia.
Qed.

Lemma chain_step_issue : forall M owner sid st sl id d st' made,
  chain_inv M owner sid st sl -> event_ok M owner sid sl (Issue id d) ->
  step M st (Issue id d) = Some (st', made) ->
  chain_inv M owner sid st' (sleep_step owner sid st sl (Issue id d)).
Proof.
  intros M owner sid st sl id d st' made (Hc & Ht & Ho & Hj) He Hs.
  destruct (clock_step M st _ st' made Hc Hs) as [Hc' _].
  unfold step in Hs. simpl in Hs, He |- *.
  destruct (negb (mem_id id (used st)) && (0 <=? d) && (d <=? M)); [|discriminate].
  inversion Hs; subst; clear Hs.
  destruct (owns owner sid id) eqn:Hown.
  - (* the sleep's next link: nothing of the sleep was pending (current = None) *)
    destruct He as (Hcur & Hz & Hl).
    refine (conj Hc' (conj Ht (conj _ _))).
    + intros j k Hin Hj'. simpl in Hin. apply in_app_or in Hin as [Hin|[Hin|[]]].
      * destruct (Ho j k Hin Hj') as [Hcj _]. congruence.
      * injection Hin as <- <-. simpl. refine (conj eq_refl (conj Hl (conj Hz _))).
        destruct (credited sl) as [|c cr] eqn:Hcr; simpl; [lia|].
        apply Hj. discriminate.
    + simpl. destruct (credited sl) as [|c cr] eqn:Hcr; [contradiction|].
      intros _. apply Hj. discriminate.
  - refine (conj Hc' (conj Ht (conj _ Hj))).
    intros j k Hin Hj'. simpl in Hin. apply in_app_or in Hin as [Hin|[Hin|[]]].
    + exact (Ho j k Hin Hj').
    + injection Hin as <- _. congruence.
Qed.

Lemma chain_step_ok : forall M owner sid st sl e st' made,
  chain_inv M owner sid st sl -> event_ok M owner sid sl e ->
  step M st e = Some (st', made) ->
  chain_inv M owner sid st' (sleep_step owner sid st sl e).
Proof.
  intros M owner sid st sl e st' made Hi He Hs.
  destruct e as [s [id|]|id d|id].
  - exact (chain_step_credit M owner sid st sl s id st' made Hi Hs).
  - (* a plain sample only raises L *)
    destruct Hi as (Hc & Ht & Ho & Hj).
    destruct (clock_step M st _ st' made Hc Hs) as [Hc' HL].
    unfold step in Hs. simpl in Hs. inversion Hs; subst. simpl.
    refine (conj Hc' (conj Ht (conj Ho _))). intros Hne. pose proof (Hj Hne). lia.
  - exact (chain_step_issue M owner sid st sl id d st' made Hi He Hs).
  - (* a release removes a pending link and changes neither L nor the sleep *)
    destruct Hi as (Hc & Ht & Ho & Hj).
    destruct (clock_step M st _ st' made Hc Hs) as [Hc' HL].
    unfold step in Hs. simpl in Hs.
    destruct (find_link id (pending st)); [|discriminate]. inversion Hs; subst. simpl.
    refine (conj Hc' (conj Ht (conj _ Hj))).
    intros j k Hin Hj'. exact (Ho j k (remove_link_in _ _ _ Hin) Hj').
Qed.

Lemma last_cons_default : forall (l : list Z) x d, last (x :: l) d = last l x.
Proof.
  induction l as [|y l IH]; intros x d; [reflexivity|].
  change (last (x :: y :: l) d) with (last (y :: l) d). rewrite !IH. reflexivity.
Qed.

(* A sample's row carries the new L; any other event leaves L alone. *)
Lemma step_made : forall cr M st e st' made, step_with cr M st e = Some (st', made) ->
  match made with Some r => after r = L st' | None => L st' = L st end.
Proof.
  intros cr M st e st' made Hs. destruct e as [s [id|]|id d|id]; simpl in Hs.
  - destruct (find_link id (pending st)); [|discriminate].
    inversion Hs; subst. reflexivity.
  - inversion Hs; subst. reflexivity.
  - destruct (_ && _); [|discriminate]. inversion Hs; subst. reflexivity.
  - destruct (find_link id (pending st)); [|discriminate].
    inversion Hs; subst. reflexivity.
Qed.

(* The chain invariant holds at the end of a run, and the final L is the last row's L. *)
Lemma chain_run : forall M owner sid h st sl sl_f rs,
  chain_inv M owner sid st sl -> chain_ok M owner sid st sl h ->
  sleep_run M owner sid st sl h = Some sl_f -> run_with anchored M st h = Some rs ->
  exists st_f, chain_inv M owner sid st_f sl_f /\ L st_f = last (map after rs) (L st).
Proof.
  intros M owner sid h. induction h as [|e h IH]; intros st sl sl_f rs Hi Hok Hsr Hr.
  - simpl in *. inversion Hsr; inversion Hr; subst. exists st. auto.
  - simpl in Hok, Hsr, Hr. unfold step in Hok, Hsr. destruct Hok as [He Hok].
    destruct (step_with anchored M st e) as [[st' made]|] eqn:Hs; [|contradiction].
    destruct (run_with anchored M st' h) as [rs1|] eqn:Hr1; [|discriminate].
    destruct (IH st' _ sl_f rs1 (chain_step_ok M owner sid st sl e st' made Hi He Hs)
      Hok Hsr Hr1) as (st_f & Hf & HL).
    exists st_f. split; [exact Hf|]. rewrite HL. inversion Hr; subst.
    pose proof (step_made _ _ _ _ _ _ Hs) as Hm.
    destruct made as [r|]; [cbn [map]; rewrite last_cons_default, Hm|rewrite Hm]; reflexivity.
Qed.

(* At the end of a chained history, sleep sid satisfies the chain invariant, and the
   final L is the last row's L (0 for the empty history, whose L is never read). *)
Lemma chain_final : forall M owner total_of h sid sl rs,
  chained M owner total_of h -> sleep_of M owner total_of sid h = Some sl ->
  rows M h = Some rs ->
  exists st_f, chain_inv M owner sid st_f sl /\ L st_f = last (map after rs) 0.
Proof.
  intros M owner total_of h sid sl rs (_ & _ & Hall) Hsl Hrows.
  assert (Hnew : forall s, chain_inv M owner sid (start s) (new_sleep (total_of sid))).
  { intros s. refine (conj (conj (NoDup_nil _) (fun _ H => H)) (conj _ (conj _ _))).
    - unfold total_ok. simpl. destruct (total_of sid) as [d0|]; simpl; [|reflexivity].
      rewrite Z.sub_0_r. auto.
    - intros id k [].
    - intros H. contradiction H. reflexivity. }
  destruct h as [|e rest].
  - inversion Hsl; inversion Hrows; subst. exists (start 0). auto.
  - destruct e as [s [id|]| |]; try discriminate. specialize (Hall sid). simpl in Hall.
    unfold rows, rows_with in Hrows.
    destruct (run_with anchored M (start s) rest) as [rs'|] eqn:Hr; [|discriminate].
    inversion Hrows; subst.
    destruct (chain_run M owner sid rest (start s) _ sl rs' (Hnew s) Hall Hsl Hr)
      as (st_f & Hf & HL).
    exists st_f. split; [exact Hf|]. rewrite HL. simpl map.
    rewrite last_cons_default. reflexivity.
Qed.

Lemma delivered_total : forall M sl, total_ok M sl -> delivered sl ->
  exists d, total sl = Millis d /\ sumZ (credited sl) = d
    /\ (0 < d -> Forall (fun c => 1 <= c <= M) (credited sl))
    /\ (d = 0 -> credited sl = [0]).
Proof.
  intros M [t rem fa cr cu] Ht (Hrem & _ & Hne). unfold total_ok in Ht. simpl in *.
  destruct t as [d0|]; [|congruence]. destruct Ht as [Hr Hd].
  rewrite Hrem in Hr. injection Hr as Hr. exists d0. split; [reflexivity|].
  split; [lia|].
  destruct Hd as [->|(_ & [[Hp Hf]|[Hz Hc]])]; [contradiction| |].
  - split; intros; [exact Hf|lia].
  - split; intros; [lia|exact Hc].
Qed.
