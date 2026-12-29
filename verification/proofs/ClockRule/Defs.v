(* The clock rule (P-A) of design revision 6: definitions only.

   Transcribed from the statements dossier, clock-proof-statements.md, section 2 (D1 to D11).
   Each definition carries the dossier's plain-words meaning and its section. Where the
   dossier's Coq was elided, the text here is a transcription choice, marked CHOICE; the
   compile log lists them all. Nothing in this file is proved and nothing is assumed.

   Standard library only. Not listed in _CoqProject until the owner approves Statements.v,
   because the proof gate rejects that file's placeholders. *)

From Coq Require Import ZArith QArith Qround List Bool.
Import ListNotations.
Open Scope Z_scope.

(* ---- D1. Time and limits ---------------------------------------------------------------

   Clock values, readings and durations are whole milliseconds, as unbounded integers. The
   link limit M stays a parameter with 1 <= M, so that small witnesses can use M = 2.
   CHOICE: the dossier opens a Section with Variable M and Hypothesis M_pos. Here M is an
   explicit argument of each definition that reads it, and each statement carries 1 <= M. *)

(* The shipped link limit, 2^31 - 1. *)
Definition max_link : Z := 2147483647.

(* The largest integer a double holds exactly together with all smaller ones, 2^53 - 1. *)
Definition max_safe : Z := 9007199254740991.

(* The largest magnitude of an ECMAScript time value, 8.64e15 ms (section 1; C12, N2).
   CHOICE: the dossier gives the number and no name. *)
Definition max_time : Z := 8640000000000000.

(* ---- D2. Events and histories ----------------------------------------------------------

   A history is what the clock sees during one attempt, in order. A turn applies its sample
   and may at that moment credit one link whose completion the turn delivers. A link is
   issued. A link is released: its fiber stopped waiting for it. A link is one Restate
   sleep: a whole short sleep, or one piece of a long one. *)
Inductive event :=
| Sample  (s : Z) (credit : option nat)   (* reading; the link this turn delivers, if any *)
| Issue   (id : nat) (d : Z)              (* a link of d ms, anchored at the current L *)
| Release (id : nat).

Definition history := list event.

(* ---- D3. Links -------------------------------------------------------------------------

   A pending link remembers its anchor (the value of L when it was issued), its duration,
   and born, the index of the last sample applied before it was issued. *)
Record link := { anchor : Z; dur : Z; born : nat }.

(* ---- D4. The rule ----------------------------------------------------------------------

   The state is L, the number of samples applied, the pending links and the ids used so
   far. *)
Record state := { L : Z; count : nat; pending : list (nat * link); used : list nat }.

(* A row belongs to one applied sample: its reading, L after it, and the link it credited. *)
Definition row := (Z * Z * option link)%type.
Definition reading (r : row) : Z := fst (fst r).
Definition after (r : row) : Z := snd (fst r).
Definition credit (r : row) : option link := snd r.

(* CHOICE (helpers the dossier elides): the pending links are an association list in issue
   order; an id is looked up and removed by its first occurrence, and ids are fresh, so
   there is only one. *)
Fixpoint find_link (id : nat) (p : list (nat * link)) : option link :=
  match p with
  | [] => None
  | (j, k) :: rest => if Nat.eqb j id then Some k else find_link id rest
  end.

Fixpoint remove_link (id : nat) (p : list (nat * link)) : list (nat * link) :=
  match p with
  | [] => []
  | (j, k) :: rest => if Nat.eqb j id then rest else (j, k) :: remove_link id rest
  end.

Definition mem_id (id : nat) (ids : list nat) : bool := existsb (Nat.eqb id) ids.

(* How a credit moves L: from L before, the credited link and the reading, to L after.
   CHOICE: D4 and D11 differ only here, so the step takes the credit rule as an argument
   and the three rules share every other line. *)
Definition credit_rule := Z -> link -> Z -> Z.

(* D4, the design's rule: L := max(L, a + d, s). *)
Definition anchored : credit_rule :=
  fun l k s => Z.max (Z.max l (anchor k + dur k)) s.

(* D11, revision 5's rule, for refutations only: L := max(L + d, s). *)
Definition rev5 : credit_rule :=
  fun l k s => Z.max (l + dur k) s.

(* D11, the anchor read at delivery, for refutations only: the delivering sample is
   applied first and the duration is added to the result, L := max(L, s) + d.
   Changed on 2026-12-11 after the statements review (F2). *)
Definition late : credit_rule :=
  fun l k s => Z.max l s + dur k.

(* D11's first form of the late rule, L := max(L, L + d, s), kept for the record only. It
   is revision 5's rule whenever d >= 0 (Refuted.late_v1_is_rev5), so refuting it refuted
   no second rule. No statement and no refutation reads it. *)
Definition late_v1 : credit_rule :=
  fun l k s => Z.max (Z.max l (l + dur k)) s.

(* One event after the first sample (D4):
   - Sample s None sets L := max(L, s).
   - Sample s (Some id) needs id pending; it applies the credit rule and removes the link.
   - Issue id d needs a fresh id and 0 <= d <= M; it adds a link anchored at the current L,
     born at the last sample applied.
   - Release id needs id pending and removes it; L does not change.
   Any other event makes the history ill-formed (None). A sample also yields its row. *)
Definition step_with (cr : credit_rule) (M : Z) (st : state) (e : event)
  : option (state * option row) :=
  match e with
  | Sample s None =>
      let l := Z.max (L st) s in
      Some ({| L := l; count := S (count st); pending := pending st; used := used st |},
            Some (s, l, None))
  | Sample s (Some id) =>
      match find_link id (pending st) with
      | None => None
      | Some k =>
          let l := cr (L st) k s in
          Some ({| L := l; count := S (count st);
                   pending := remove_link id (pending st); used := used st |},
                Some (s, l, Some k))
      end
  | Issue id d =>
      if negb (mem_id id (used st)) && (0 <=? d) && (d <=? M)
      then Some ({| L := L st; count := count st;
                    pending := pending st
                      ++ [(id, {| anchor := L st; dur := d; born := pred (count st) |})];
                    used := id :: used st |},
                 None)
      else None
  | Release id =>
      match find_link id (pending st) with
      | None => None
      | Some _ =>
          Some ({| L := L st; count := count st;
                   pending := remove_link id (pending st); used := used st |},
                None)
      end
  end.

(* The rows of the events after the first sample, from a given state. *)
Fixpoint run_with (cr : credit_rule) (M : Z) (st : state) (h : history)
  : option (list row) :=
  match h with
  | [] => Some []
  | e :: rest =>
      match step_with cr M st e with
      | None => None
      | Some (st', made) =>
          match run_with cr M st' rest with
          | None => None
          | Some rs => Some (match made with Some r => r :: rs | None => rs end)
          end
      end
  end.

(* The state after a first sample reading s: L is s, one sample applied, nothing pending. *)
Definition start (s : Z) : state :=
  {| L := s; count := 1%nat; pending := []; used := [] |}.

(* The rows of a history, or None when it is ill-formed. The first event must be a sample
   with no credit; it sets L to its reading.
   CHOICE: the empty history has no rows and is well-formed. C1 as written needs this: its
   prefix h1 may be empty. *)
Definition rows_with (cr : credit_rule) (M : Z) (h : history) : option (list row) :=
  match h with
  | [] => Some []
  | Sample s None :: rest =>
      match run_with cr M (start s) rest with
      | None => None
      | Some rs => Some ((s, s, None) :: rs)
      end
  | _ => None
  end.

Definition step (M : Z) := step_with anchored M.
Definition rows (M : Z) (h : history) : option (list row) := rows_with anchored M h.
Definition well_formed (M : Z) (h : history) : Prop := rows M h <> None.

(* D11. The two other rules, for refutations only. *)
Definition rows_rev5 (M : Z) (h : history) : option (list row) := rows_with rev5 M h.
Definition rows_late (M : Z) (h : history) : option (list row) := rows_with late M h.

(* ---- D5. Peak --------------------------------------------------------------------------

   The largest number the clock has been shown up to row i: every reading so far, and
   anchor + dur of every link credited so far. *)
Definition shown (r : row) : list Z :=
  reading r :: match credit r with Some k => [anchor k + dur k] | None => [] end.

(* CHOICE: the largest of a list, and 0 for the empty list. peak reads a non-empty list
   whenever the history has a row, so the 0 is never reached under a statement. *)
Definition max_list (l : list Z) : Z :=
  match l with
  | [] => 0
  | x :: xs => fold_left Z.max xs x
  end.

Definition peak (rs : list row) (i : nat) : Z :=
  max_list (flat_map shown (firstn (S i) rs)).

(* ---- D6. True time and its hypotheses --------------------------------------------------

   A truth assignment T gives each applied sample a true time, a rational number of
   milliseconds. E is the largest clock error and lead the early-fire allowance.
   H1: no reading is more than E ahead of true time.
   H2: true time does not go backwards.
   H3, the early-fire hypothesis: the sample that credits a link of positive duration d was
   read at least d - lead after the sample of the turn that issued the link. It constrains
   credited links only.
   CHOICE: the fields are named timed_H0 to timed_H3, not H0 to H3, so they do not collide
   with hypothesis names Coq generates. *)
Record timed (rs : list row) (T : nat -> Q) (E lead : Q) : Prop := {
  timed_H0 : (0 <= lead)%Q;
  timed_H1 : forall i r, nth_error rs i = Some r ->
               (inject_Z (reading r) <= T i + E)%Q;
  timed_H2 : forall i, (T i <= T (S i))%Q;
  timed_H3 : forall i r k, nth_error rs i = Some r -> credit r = Some k -> 0 < dur k ->
               (T (born k) + inject_Z (dur k) - lead <= T i)%Q }.

(* ---- D7. Credit count and credit depth -------------------------------------------------

   credits rs i counts the rows up to i that credit a link of positive duration.
   CHOICE: the dossier calls the test `positive`; that name is the standard library's type
   of positive numbers, so it is `positive_credit` here. *)
Definition positive_credit (r : row) : bool :=
  match credit r with Some k => 0 <? dur k | None => false end.

Definition credits (rs : list row) (i : nat) : nat :=
  length (filter positive_credit (firstn (S i) rs)).

(* depth rs i is the length of the longest chain of positive credits up to row i, where a
   credit extends a chain when its link was issued after the chain's last credit was
   applied. Two overlapping sleeps have count 2 and depth 1; a long sleep of three links
   has count 3 and depth 3. As the dossier's comment gives it:
     depth of row i = max (depth of row i-1,
        match credit with Some k => depth of row (born k) + (if 0 <? dur k then 1 else 0)
                        | None => 0 end).
   depth_upto rs done appends the depths of rs to done, the depths of the rows before.
   CHOICE: the depth before row 0 is 0, and so is the depth of a row that does not exist
   (born k always exists in a well-formed history). *)
Fixpoint depth_upto (rs : list row) (done : list nat) : list nat :=
  match rs with
  | [] => done
  | r :: rest =>
      let before := last done 0%nat in
      let own :=
        match credit r with
        | Some k => (nth (born k) done 0 + (if (0 <? dur k)%Z then 1 else 0))%nat
        | None => 0%nat
        end in
      depth_upto rest (done ++ [Nat.max before own])
  end.

Definition depth (rs : list row) (i : nat) : nat := nth i (depth_upto rs []) 0%nat.

(* ---- D8. Sleeps and chains -------------------------------------------------------------

   A sleep has a duration: a whole number of milliseconds, or forever. *)
Inductive duration := Millis (d : Z) | Forever.

(* The executor delivers a sleep through a chain of links. remaining starts at the
   duration; credited lists the lengths of the links credited so far, oldest first;
   current is the link issued and not yet credited; first_anchor is the anchor of the
   sleep's first link. *)
Record sleep := { total : duration; remaining : duration; first_anchor : Z;
                  credited : list Z; current : option nat }.

(* Each link of a finite sleep with r ms remaining has a length c with 1 <= c <= min(r, M);
   a 0 ms sleep has one link of length 0. A link of an infinite sleep has 1 <= c <= M. *)
Definition link_ok (M : Z) (rem : duration) (c : Z) : Prop :=
  match rem with
  | Millis 0 => c = 0
  | Millis r => 1 <= c <= Z.min r M
  | Forever  => 1 <= c <= M
  end.

(* When a link is credited, remaining drops by its length. *)
Definition less (rem : duration) (c : Z) : duration :=
  match rem with
  | Millis r => Millis (r - c)
  | Forever => Forever
  end.

(* The sleep is delivered when a credit brings remaining to 0. *)
Definition delivered (sl : sleep) : Prop :=
  remaining sl = Millis 0 /\ current sl = None /\ credited sl <> [].

(* CHOICE, the largest in this file. The dossier elides `chained` and gives it the
   signature `chained (owner : nat -> option nat) (h : history)`, with the comment: every
   link has one owning sleep; each sleep has at most one pending link; each link satisfies
   link_ok for its sleep's remaining; a chain's next link is issued after the previous
   link's credit. What follows fills that in. It adds one argument the dossier's signature
   lacks: total_of, the requested duration of each sleep, since link_ok needs it and
   nothing else supplies it. owner maps a link id to its sleep's id. *)

(* Whether link id belongs to sleep sid. *)
Definition owns (owner : nat -> option nat) (sid id : nat) : bool :=
  match owner id with Some s => Nat.eqb s sid | None => false end.

(* A sleep of duration t before any of its links is issued. first_anchor is a placeholder
   until the first link is issued. *)
Definition new_sleep (t : duration) : sleep :=
  {| total := t; remaining := t; first_anchor := 0; credited := []; current := None |}.

(* How one event changes sleep sid, given the clock state before the event.
   - Issuing one of its links makes that link current; the first one sets first_anchor.
   - Crediting one of its links (only a Sample ... (Some id) event does that) lowers
     remaining by the link's length, records the length, and clears current.
   - A release changes nothing: the released link stays current for good, so the sleep is
     never delivered and gets no further link.
   - Events of other sleeps change nothing. *)
Definition sleep_step (owner : nat -> option nat) (sid : nat) (st : state) (sl : sleep)
  (e : event) : sleep :=
  match e with
  | Issue id _ =>
      if owns owner sid id
      then {| total := total sl; remaining := remaining sl;
              first_anchor :=
                match credited sl with [] => L st | _ :: _ => first_anchor sl end;
              credited := credited sl; current := Some id |}
      else sl
  | Sample _ (Some id) =>
      if owns owner sid id
      then match find_link id (pending st) with
           | Some k =>
               {| total := total sl; remaining := less (remaining sl) (dur k);
                  first_anchor := first_anchor sl;
                  credited := credited sl ++ [dur k]; current := None |}
           | None => sl
           end
      else sl
  | _ => sl
  end.

(* What issuing a link of length d asks of its sleep: no link of the sleep is outstanding
   (so the previous link, if any, was credited first, and the sleep has at most one pending
   link); the sleep is not already delivered (remaining 0 with nothing credited is the
   0 ms sleep before its single link); and the length fits what remains. *)
Definition issue_ok (M : Z) (sl : sleep) (d : Z) : Prop :=
  current sl = None
  /\ (remaining sl = Millis 0 -> credited sl = [])
  /\ link_ok M (remaining sl) d.

Definition event_ok (M : Z) (owner : nat -> option nat) (sid : nat) (sl : sleep)
  (e : event) : Prop :=
  match e with
  | Issue id d => if owns owner sid id then issue_ok M sl d else True
  | _ => True
  end.

(* Sleep sid obeys the chain discipline through the events h, from clock state st. *)
Fixpoint chain_ok (M : Z) (owner : nat -> option nat) (sid : nat) (st : state)
  (sl : sleep) (h : history) : Prop :=
  match h with
  | [] => True
  | e :: rest =>
      event_ok M owner sid sl e
      /\ match step M st e with
         | Some (st', _) => chain_ok M owner sid st' (sleep_step owner sid st sl e) rest
         | None => False
         end
  end.

(* Sleep sid after the events h, from clock state st; None when the history is ill-formed. *)
Fixpoint sleep_run (M : Z) (owner : nat -> option nat) (sid : nat) (st : state)
  (sl : sleep) (h : history) : option sleep :=
  match h with
  | [] => Some sl
  | e :: rest =>
      match step M st e with
      | Some (st', _) => sleep_run M owner sid st' (sleep_step owner sid st sl e) rest
      | None => None
      end
  end.

(* Sleep sid at the end of a history. *)
Definition sleep_of (M : Z) (owner : nat -> option nat) (total_of : nat -> duration)
  (sid : nat) (h : history) : option sleep :=
  match h with
  | [] => Some (new_sleep (total_of sid))
  | Sample s None :: rest =>
      sleep_run M owner sid (start s) (new_sleep (total_of sid)) rest
  | _ => None
  end.

(* A chained history: well-formed, every link has an owning sleep, and every sleep obeys
   the chain discipline. The definition does not fix how a long sleep is cut, so the
   theorems hold for the greedy cut and for any other. *)
Definition chained (M : Z) (owner : nat -> option nat) (total_of : nat -> duration)
  (h : history) : Prop :=
  well_formed M h
  /\ (forall id d, In (Issue id d) h -> owner id <> None)
  /\ (forall sid,
        match h with
        | Sample s None :: rest =>
            chain_ok M owner sid (start s) (new_sleep (total_of sid)) rest
        | _ => True
        end).

(* ---- D9. Rounding ----------------------------------------------------------------------

   A requested duration is a non-negative rational; the issued duration is its ceiling. An
   infinite request is Forever.
   CHOICE: the dossier gives D9 in words only. The request type and round_up are new names;
   C2 is stated on Qceiling itself. Non-negativity is a hypothesis of C2, not of the type. *)
Inductive request := Finite (q : Q) | Infinite.

Definition round_up (r : request) : duration :=
  match r with
  | Finite q => Millis (Qceiling q)
  | Infinite => Forever
  end.

(* ---- D10. Erasure ----------------------------------------------------------------------

   erase h removes every Issue and Release event whose link is never credited in h. *)
Definition credited_ids (h : history) : list nat :=
  flat_map (fun e => match e with Sample _ (Some id) => [id] | _ => [] end) h.

Definition keeps (ids : list nat) (e : event) : bool :=
  match e with
  | Sample _ _ => true
  | Issue id _ => mem_id id ids
  | Release id => mem_id id ids
  end.

Definition erase (h : history) : history := filter (keeps (credited_ids h)) h.
