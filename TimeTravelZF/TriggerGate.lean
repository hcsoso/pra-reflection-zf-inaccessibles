import TimeTravelZF.TriggerValue

/-! The saved code is the tick of the last slot before the return pair.
That slot is the insert p or the second roof Q. The first representative
is its physical index v. No search among equal points is used. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Trigger
open Game

def dot (N i k : Nat) (roof : Bool := true) : Dot := ⟨roof,k,N,List.range i⟩

def isCollection : Trigger → Bool
  | .collectAt _ => true
  | _ => false

def specialTest (N v k : Nat) (L : Ledger) (C : ZF.Formula) (params : List Nat)
    (past : Board) : Trigger → Bool
  | .left | .right => decide (L[k]? = some (some (.insert C params)) ∧
      C.Scoped (params.length+1))
  | .collectAt a => decide (0 < v ∧ 0 < k ∧ a < params.length ∧ C.Scoped (params.length+2) ∧
      params.all (fun i => decide (i < v-1)) = true ∧
      past.dots[v-1]? = some (dot N (v-1) (k-1)) ∧ params.getD a 0 < v-1 ∧
      past.below (params.getD a 0) (v-1) = true)

def pageTest (N v k : Nat) (L : Ledger) (C : ZF.Formula) (params : List Nat)
    (t : Trigger) (past : Board) : Bool :=
  decide (past.dots.length = v+2 ∧ 1 < past.budget ∧
    past.dots[v]? = some (dot N v k t.isCollection) ∧
    past.dots[v+1]? = some (dot N (v+1) (k+1))) &&
  specialTest N v k L C params past t

def liveTest (N v k : Nat) (s : State) (t : Trigger) : Bool :=
  decide (s.now.dots[v]? = some (dot N v k t.isCollection) ∧
    s.now.dots[v+1]? = some (dot N (v+1) (k+1)) ∧
    s.now.dots[v+2]? = some (dot N (v+2) (k+2)))

def gate (N : Nat) (next : EntryTest) : EntryTest := fun s L w ctx =>
  match w.kind with
  | .trigger t C =>
    match w.reps with
    | [] => false
    | v :: params =>
      decide (ctx = [] ∧ w.data = [] ∧ w.nums = [] ∧ w.hole = hole C t ∧
        sourceGrade (F.embed C) + 3 ≤ N) &&
      params.all (fun i => decide (i < v)) && liveTest N v w.code s t &&
      s.archive[w.code+2]?.any (pageTest N v w.code L C params t)
  | _ => next s L w ctx

structure Support (N v k : Nat) (s : State) (L : Ledger) (C : ZF.Formula)
    (params : List Nat) (t : Trigger) : Prop where
  paid : sourceGrade (F.embed C) + 3 ≤ N
  early : ∀ i ∈ params, i < v
  last : s.now.dots[v]? = some (dot N v k t.isCollection)
  key : s.now.dots[v+1]? = some (dot N (v+1) (k+1))
  mark : s.now.dots[v+2]? = some (dot N (v+2) (k+2))
  page : ∃ past, s.archive[k+2]? = some past ∧ pageTest N v k L C params t past = true

variable {N v k : Nat} {s u : State} {L M : Ledger} {C : ZF.Formula}
    {params : List Nat} {t : Trigger} {P : List Site} {next : EntryTest} {w : Frame}

theorem gate_iff {ctx : List Body} (hk : w.kind = .trigger t C)
    (hr : w.reps = v :: params) :
    entry P (gate N next) s L w ctx = true ↔
      ctx = [] ∧ w.data = [] ∧ w.nums = [] ∧ w.hole = hole C t ∧
      Support N v w.code s L C params t := by
  simp [entry,tableTest,gate,hk,hr,liveTest,List.all_eq_true,Option.any_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨c,d,n,h,p⟩,a⟩,l,g,m⟩,b⟩
    exact ⟨c,d,n,h,p,a,l,g,m,b⟩
  · rintro ⟨c,d,n,h,p,a,l,g,m,b⟩
    exact ⟨⟨⟨⟨c,d,n,h,p⟩,a⟩,l,g,m⟩,b⟩

theorem exact_copy {i : Nat} {d : Dot} (m : Passage s u id N) (cap : Capped N u.now)
    (hd : s.now.dots[i]? = some d) (full : d.credit = N) : u.now.dots[i]? = some d := by
  obtain ⟨e,he,tick,roof,hist⟩ := m.copy.lookup hd
  have low := m.funds hd he
  rw [full,Nat.min_self] at low
  have high := cap _ (List.mem_of_getElem? he)
  have paid := (Nat.le_antisymm high low).trans full.symm
  rw [List.map_id] at hist
  have eq : e = d := by cases e; cases d; congr
  exact eq ▸ he

theorem page_extend {past : Board} (ext : Extends L M)
    (h : pageTest N v k L C params t past = true) :
    pageTest N v k M C params t past = true := by
  rw [pageTest,Bool.and_eq_true] at h ⊢
  refine ⟨h.1,?_⟩
  have p := h.2
  cases t <;> simp only [specialTest,decide_eq_true_eq] at p ⊢
  · exact ⟨ext p.1,p.2⟩
  · exact ⟨ext p.1,p.2⟩
  · exact p

theorem Support.carry (h : Support N v k s L C params t) (m : Passage s u id N)
    (cap : Capped N u.now) (ext : Extends L M) : Support N v k u M C params t := by
  obtain ⟨past,read,ok⟩ := h.page
  exact ⟨h.paid,h.early,exact_copy m cap h.last rfl,exact_copy m cap h.key rfl,
    exact_copy m cap h.mark rfl,past,m.page read,page_extend ext ok⟩

theorem Support.freeze (h : Support N v k s L C params t) (ok : Caps N s)
    (x : Nat) : Support N v k (Replay.page N s x) L C params t := by
  apply h.carry (page_pass N s x N) _ (Extends.refl _)
  have cap : Caps N (paidBoard N s x) := ok
  exact ((cap.inserts 2 x).roofs 1).1

theorem Support.accept (h : Support N v k s L C w.reps t) (ok : Caps N s)
    (x : Nat) : entry P (gate N next) (Replay.page N s x) L
      (frame w v C t (.trigger t C) k []) [] = true :=
  (gate_iff (t := t) (C := C) (v := v) (params := w.reps) rfl rfl).2
    ⟨rfl,rfl,rfl,rfl,h.freeze ok x⟩

theorem delivered {c : Resumption} {moves : List Move}
    (h : Delivered N (entry P (gate N next)) L moves c) (hk : c.frame.kind = .trigger t C) :
    ∃ v params e, c.frame.reps = v :: params ∧ c.frame.data = [] ∧ c.frame.nums = [] ∧
      c.frame.hole = hole C t ∧ Support N v c.frame.code c.out L C params t ∧
      c.inputs = [(c.frame.expected c.out id,e)] ∧
      Valid N (entry P (gate N next)) L c.out (c.frame.expected c.out id) e := by
  obtain ⟨b,K,deps,e,ext,checked,_,_,pass,inputs⟩ := h.origin
  cases hr : c.frame.reps with
  | nil => simp [entry,tableTest,gate,hk,hr] at checked
  | cons v params =>
    obtain ⟨empty,d,n,holeEq,cert⟩ := (gate_iff hk hr).1 checked
    have nil : deps = [] := by simpa using empty
    subst deps
    refine ⟨v,params,e,rfl,d,n,holeEq,cert.carry (pass N) (caps_run h.legal).1 ext,inputs,?_⟩
    exact h.inputs (c.frame.expected c.out id,e) (by rw [inputs]; exact List.mem_cons_self ..)

end TimeTravelZF.Aux.Replay.Trigger
