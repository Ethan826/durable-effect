(* The clock rule (P-A) of design revision 6: statements C1 to C16 and C12a, with no proofs.

   Transcribed from the statements dossier, clock-proof-statements.md, section 3. This is
   the file the owner approves. Every theorem ends in a placeholder: nothing here is
   proved, and the placeholders stay only until that approval. No other file of this
   folder may contain one.

   Above each statement: the dossier's label now, its source, and the label a proof would
   give it. Every statement quantifies over every M with 1 <= M and every history, of any
   length and with any number of links pending at once. L_i is `after` of row i.

   RO is the review's oracle (#48 comment 7144035354). SC is the dossier author's scratch
   check, stmt_check.py. Both are bounded runs: evidence, not proof. *)

From Coq Require Import ZArith QArith Qround List Bool.
From ClockRule Require Import Defs.
Import ListNotations.
Open Scope Z_scope.

(* C1. S8 part P1, the model's half.
   Label: unresolved (true by construction of a fold; no run targets it). Target: derived.
   Rows depend only on the events so far: the rows of a prefix are a prefix of the rows.
   So two attempts with the same events up to a cut have the same L up to it. That they
   have the same events is S2, outside this model. *)
Theorem C1 : forall M, 1 <= M -> forall h1 h2 rs,
  rows M (h1 ++ h2) = Some rs ->
  exists rs1 rs2, rows M h1 = Some rs1 /\ rs = rs1 ++ rs2.
Admitted.

(* C2. S8 part P3, rounding.
   Label: published. Source: Coq standard library 8.20.1, QArith.Qround: Qle_ceiling,
   Qceiling_lt and Qceiling_Z with Qceiling_comp (names confirmed against the pinned
   library). Target: published; the proof will cite those lemmas.
   For a rational q >= 0: q <= ceil q < q + 1, and ceil q = q when q is whole. *)
Theorem C2 : forall q : Q, (0 <= q)%Q ->
  (q <= inject_Z (Qceiling q))%Q
  /\ (inject_Z (Qceiling q) < q + 1)%Q
  /\ (forall z : Z, (q == inject_Z z)%Q -> Qceiling q = z).
Admitted.

(* C3. S8 part P6, first half; HLC Theorem 3 for histories with no credit.
   Label: experimentally checked: RO ("oracle-L mismatch", 0 cases), SC. Target: derived.
   Closed form: L is exactly the largest of the readings and credited deadlines so far. *)
Theorem C3 : forall M, 1 <= M -> forall h rs i r,
  rows M h = Some rs -> nth_error rs i = Some r ->
  after r = peak rs i.
Admitted.

(* C4. S8 part P2.
   Label: experimentally checked: RO, SC. Target: derived (from C3).
   L never decreases. *)
Theorem C4 : forall M, 1 <= M -> forall h rs i j ri rj,
  rows M h = Some rs -> (i <= j)%nat ->
  nth_error rs i = Some ri -> nth_error rs j = Some rj ->
  after ri <= after rj.
Admitted.

(* C5. S8 part P4.
   Label: experimentally checked: RO, SC. Target: derived (from C3).
   L is at least every applied sample so far. *)
Theorem C5 : forall M, 1 <= M -> forall h rs i j ri rj,
  rows M h = Some rs -> (j <= i)%nat ->
  nth_error rs i = Some ri -> nth_error rs j = Some rj ->
  reading rj <= after ri.
Admitted.

(* C6. S8 part P6.
   Label: experimentally checked: RO, SC. Target: derived (from C3).
   L is an integer (by its type); L_i >= reading_0; and L_i is at most the larger of the
   largest reading up to i and the largest anchor + dur over links credited up to i. The
   upper bound is stated without `peak`: some row up to i shows a number at least L_i. *)
Theorem C6 : forall M, 1 <= M -> forall h rs i r,
  rows M h = Some rs -> nth_error rs i = Some r ->
  (forall r0, nth_error rs 0 = Some r0 -> reading r0 <= after r)
  /\ (exists j rj, (j <= i)%nat /\ nth_error rs j = Some rj
        /\ (after r <= reading rj
            \/ exists k, credit rj = Some k /\ after r <= anchor k + dur k)).
Admitted.

(* C7. S8 part P6, overlap.
   Label: experimentally checked: SC, for two and three links. Target: derived (from C6).
   If the only links credited up to row i have one anchor a, then L_i is at most the larger
   of the largest reading up to i and a plus the largest credited duration. Two 10 ms
   sleeps issued in one turn credit at most a + 10. *)
Theorem C7 : forall M, 1 <= M -> forall h rs i r a,
  rows M h = Some rs -> nth_error rs i = Some r ->
  (forall j rj k, (j <= i)%nat -> nth_error rs j = Some rj -> credit rj = Some k ->
     anchor k = a) ->
  exists j rj, (j <= i)%nat /\ nth_error rs j = Some rj
    /\ (after r <= reading rj
        \/ exists k, credit rj = Some k /\ after r <= a + dur k).
Admitted.

(* C8. New; not in S8.
   Label: experimentally checked: SC. Target: derived (from C3).
   A sleep takes at least its length: when a link with anchor a and duration d is credited
   at row i, L_i >= a + d. *)
Theorem C8 : forall M, 1 <= M -> forall h rs i r k,
  rows M h = Some rs -> nth_error rs i = Some r -> credit r = Some k ->
  anchor k + dur k <= after r.
Admitted.

(* C9. S8 parts P3 and P9.
   Label: experimentally checked: RO (greedy cut, limit 2, d <= 3). Target: derived.
   For a chained history and a delivered sleep: its total is Millis d for some d (so a
   Forever sleep is never delivered); its credited link lengths sum to d; if d > 0 each is
   between 1 and M; if d = 0 there is one link of length 0. A link counts as credited only
   through a Sample ... (Some id) event, which is how sleep_step records one. *)
Theorem C9 : forall M, 1 <= M -> forall owner total_of h sid sl,
  chained M owner total_of h ->
  sleep_of M owner total_of sid h = Some sl ->
  delivered sl ->
  exists d, total sl = Millis d
    /\ fold_right Z.add 0 (credited sl) = d
    /\ (0 < d -> Forall (fun c => 1 <= c <= M) (credited sl))
    /\ (d = 0 -> credited sl = [0]).
Admitted.

(* C10. New; follows P3.
   Label: unresolved (no run has chains and checks this). Target: derived (from C8, C4, C9).
   When a sleep of total Millis d is delivered at row i, L_i >= first_anchor + d. The
   delivering row is the last row of the history that ends with the crediting sample. *)
Theorem C10 : forall M, 1 <= M -> forall owner total_of h1 s id sid sl d rs0 r,
  chained M owner total_of (h1 ++ [Sample s (Some id)]) ->
  owner id = Some sid ->
  sleep_of M owner total_of sid (h1 ++ [Sample s (Some id)]) = Some sl ->
  delivered sl -> total sl = Millis d ->
  rows M (h1 ++ [Sample s (Some id)]) = Some (rs0 ++ [r]) ->
  first_anchor sl + d <= after r.
Admitted.

(* C11. S8 part P3, last clause.
   Label: experimentally checked: SC (inside C3). Target: derived.
   A link of duration 0 changes L only through its sample: crediting it gives
   L_i = max(L_{i-1}, reading_i). A credit is never at row 0, so the row is S i. *)
Theorem C11 : forall M, 1 <= M -> forall h rs i r' r k,
  rows M h = Some rs ->
  nth_error rs i = Some r' -> nth_error rs (S i) = Some r ->
  credit r = Some k -> dur k = 0 ->
  after r = Z.max (after r') (reading r).
Admitted.

(* C12a. S8's scope; P6. The step at which the limit can first be passed.
   Label: unresolved (an argument). Target: derived.
   With the link limit at most the shipped one: at a row i before which every L is at most
   max_safe, and whose own reading is at most 8.64e15, the anchor of the credited link is
   at most max_safe, and the deadline anchor + dur and the new L are at most
   max_safe + max_link, which is below 2^54 (NonVacuity.limit_below_2_54). So the first L
   above max_safe, if any, comes from one max of values in that range. Nothing is asked of
   earlier readings: each is at most the L of its own row. *)
Theorem C12a : forall M, 1 <= M <= max_link -> forall h rs i r,
  rows M h = Some rs -> nth_error rs i = Some r ->
  (forall j rj, (j < i)%nat -> nth_error rs j = Some rj -> after rj <= max_safe) ->
  reading r <= max_time ->
  (forall k, credit r = Some k ->
     anchor k <= max_safe /\ anchor k + dur k <= max_safe + max_link)
  /\ after r <= max_safe + max_link.
Admitted.

(* C12. S8's scope; P6. C12a with the lower bounds the double-precision argument needs.
   Label: unresolved (an argument). Target: derived (from C12a, C4 and C5).
   If also the first reading is at least -8.64e15, then at row i the anchor of the credited
   link, its deadline and the new L are all at least -8.64e15. L never falls below the
   first reading, so no other reading needs a lower bound. With C12a: anchors lie between
   -max_time and max_safe, where a double is exact, and a deadline or a new L lies between
   -max_time and max_safe + max_link. *)
Theorem C12 : forall M, 1 <= M <= max_link -> forall h rs i r,
  rows M h = Some rs -> nth_error rs i = Some r ->
  (forall j rj, (j < i)%nat -> nth_error rs j = Some rj -> after rj <= max_safe) ->
  (forall r0, nth_error rs 0 = Some r0 -> - max_time <= reading r0) ->
  reading r <= max_time ->
  (forall k, credit r = Some k ->
     - max_time <= anchor k <= max_safe
     /\ - max_time <= anchor k + dur k <= max_safe + max_link)
  /\ - max_time <= after r <= max_safe + max_link.
Admitted.

(* C13. S8 part P5 (S8'), sharper form.
   Label: experimentally checked: SC. Target: derived.
   Under H0 to H3, L_i <= T_i + E + lead * depth. The allowance grows with the longest
   chain of credits, not with their number. *)
Theorem C13 : forall M, 1 <= M -> forall h rs T E lead,
  rows M h = Some rs -> timed rs T E lead ->
  forall i r, nth_error rs i = Some r ->
    (inject_Z (after r) <= T i + E + lead * inject_Z (Z.of_nat (depth rs i)))%Q.
Admitted.

(* C14. S8 part P5 (S8'), as written.
   Label: experimentally checked: RO (integer times), SC (half-unit times).
   Target: derived (from C13, since depth <= credits).
   Under H0 to H3, L_i <= T_i + E + lead * (number of positive credits up to i). *)
Theorem C14 : forall M, 1 <= M -> forall h rs T E lead,
  rows M h = Some rs -> timed rs T E lead ->
  forall i r, nth_error rs i = Some r ->
    (inject_Z (after r) <= T i + E + lead * inject_Z (Z.of_nat (credits rs i)))%Q.
Admitted.

(* C15. S8 part P7, second half.
   Label: unresolved (immediate from C5). Target: derived.
   If a value c is at most reading_i, then c <= L_i. With c the host's reading when an
   operation completed, this is P7's second sentence under its own hypothesis. *)
Theorem C15 : forall M, 1 <= M -> forall h rs i r c,
  rows M h = Some rs -> nth_error rs i = Some r ->
  c <= reading r -> c <= after r.
Admitted.

(* C16. S8 part P8, first sentence.
   Label: experimentally checked: SC. Target: derived.
   Links that are never credited do not matter. A released sleep, and a link whose timer
   fired but whose sample was never applied, add nothing. *)
Theorem C16 : forall M, 1 <= M -> forall h,
  well_formed M h -> rows M (erase h) = rows M h.
Admitted.
