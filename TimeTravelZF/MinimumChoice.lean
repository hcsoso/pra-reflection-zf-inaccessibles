import TimeTravelZF.MinimumStack

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Least
open Game

variable {P : List Site} {N j k i : Nat} {s : State} {w : Frame} {L : Ledger}
    {A : F} {xs : Slots} {e : Evidence} {moves : List Move} {c : Resumption}

def select (N : Nat) (s : State) (xs : Slots) (i : Nat) (p : Evidence) :
    Option Resumption := do
  let (_,d) ← xs[0]?
  let (_,neg) ← xs[i+1]?
  call N s d (.number i (.pair p neg))

theorem select_correct (ok : run N (seed N) moves = some s)
    (typed : xs.map Prod.fst = expected s w A j)
    (valid : Holds N (check P N) L s xs) (small : i < j)
    (yes : Valid N (check P N) L s (instanceAt s w A i) e) :
    ∃ c, select N s xs i e = some c ∧ Delivered N (check P N) L moves c := by
  have find {n : Nat} {B : Body} (h : (expected s w A j)[n]? = some B) :
      ∃ d, xs[n]? = some (B,d) ∧ Valid N (check P N) L s B d := by
    rw [← typed,List.getElem?_map] at h
    obtain ⟨⟨_,d⟩,read,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨d,read,valid _ (List.mem_of_getElem? read)⟩
  obtain ⟨d,head,deny⟩ := find (n := 0) (B := (goal s w A).neg) rfl
  obtain ⟨neg,atI,lower⟩ := find (n := i+1) (B := (question s w A i).neg)
    (by simp [expected,List.getElem?_range small])
  obtain ⟨r,exec,done⟩ := call_correct ok deny (offer yes lower)
  exact ⟨r,by simp only [select,head,atI,bind,Option.bind,exec],done⟩

theorem readGate (kind : w.kind = .minimum)
    (h : check P N s L w (xs.map Prod.fst) = true) :
    ∃ j ns A, w.nums = j :: ns ∧ w.hole = smaller A ∧ Fits s {w with nums := ns} A ∧
      xs.map Prod.fst = expected s {w with nums := ns} A j := by
  simp only [check,entry,tableTest,tests,Trigger.gate,Reg.gate,gate,kind,reduceCtorEq,ite_false] at h
  cases hn : w.nums with
  | nil => simp [hn] at h
  | cons j ns =>
    simp only [hn,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    exact ⟨j,ns,_,rfl,h.1.1,⟨h.1.2.1,h.2⟩,h.1.2.2⟩

def respond (N : Nat) (s : State) : Slots → Option Resumption
  | (_, .number i (.pair _ p)) :: deps => select N s deps i p
  | _ => none

theorem respond_correct (del : Delivered N (check P N) L moves c)
    (kind : c.frame.kind = .minimum) :
    ∃ r, respond N c.out c.inputs = some r ∧ Delivered N (check P N) L (moves ++ [c.move]) r := by
  obtain ⟨b,K,deps,v,_,admit,_,_,maps,inputs⟩ := del.origin
  obtain ⟨j,ns,D,nums,hole,fit,typed⟩ := readGate kind admit
  let a := {c.frame with nums := ns}
  have eq : c.frame.expected c.out id = question c.out a D j := by
    rw [Frame.expected,nums,hole]
    rfl
  have good := del.inputs
  rw [inputs,eq] at good
  have arg : Valid N (check P N) L c.out (question c.out a D j) v :=
    good _ (List.mem_cons_self ..)
  obtain ⟨i,p,rfl,small,yes⟩ := challenge arg
  have image := fit.image (maps 0) (frozenSat b) (saturated_run del.legal) typed
  obtain ⟨r,exec,done⟩ := select_correct del.legal image
    (fun _ h => good _ (List.mem_cons_of_mem _ h)) small yes
  exact ⟨r,by rw [inputs]; exact exec,done⟩

end TimeTravelZF.Aux.Replay.Least
