import TimeTravelZF.InaccessibleFold
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping
namespace Machine
variable {m : Nat}

def paid (s : State) := {s with now := {s.now with counter := s.now.counter-1}}

def counter := leftCode.apply₁ (rightCode.apply₁ rest)

def debit : Program 3 :=
  let ctl := pairCode.apply₂ (pred.apply₁ counter) pin
  let b := pairCode.apply₂ dots (pairCode.apply₂ graph (pairCode.apply₂ marks ctl))
  pairCode.apply₂ pages b

theorem counterOK (N : Nat) (s : State) (h : Nat) :
    counter.eval (three N s.code h) = s.now.counter := by
  simp only [counter,rest,current,app₁,project,second₃,State.code,Board.code,
    eval_leftCode,eval_rightCode,unpair_pair]

theorem debitOK (N : Nat) (s : State) (h : Nat) :
    debit.eval (three N s.code h) = (paid s).code := by
  simp only [debit,pages,dots,graph,marks,counter,rest,current,pin,app₁,app₂,project,second₃,
    State.code,Board.code,eval_leftCode,eval_rightCode,unpair_pair,eval_pred,eval_pairCode,paid]

def extract : Program 1 :=
  ifZero.apply₃ (.proj 0) (constNat 1 0) (Program.succ.apply₁ (rightCode.apply₁ pred))

theorem extractOK (r : Option (Bool × State)) :
    extract.eval (Fin.cases (packed r) Fin.elim0) = saved (r.map Prod.snd) := by
  cases r with
  | none => rfl
  | some y =>
    obtain ⟨c,s⟩ := y
    simp only [extract,packed,node,app₃,app₁,project,Fin.cases_zero,eval_ifZero,eval_pred,
      Nat.add_sub_cancel,eval_rightCode,unpair_pair,successor,Nat.succ_ne_zero,↓reduceIte]
    rfl

def charge (fold : Program 2) :=
  let data := pairCode.apply₂ (.proj 0) debit
  let run := extract.apply₁ (fold.apply₂ arg data)
  let fail := constNat 3 0
  ifZero.apply₃ counter fail (ifZero.apply₃ arg fail run)

theorem chargeOK (fold : Program 2) (N : Nat) (s : State) (h : Nat) :
    (charge fold).eval (three N s.code h) =
      if s.now.counter = 0 then 0 else if h = 0 then 0 else
        extract.eval (Fin.cases (fold.eval (two h (pair N (paid s).code))) Fin.elim0) := by
  simp only [charge,arg,app₁,app₂,app₃,project,first₃,last₃,counterOK,debitOK,eval_pairCode,
    eval_ifZero,eval_constNat]

def drawCode (n : Nat) := charge (batchFold n)

theorem batch_nil {l : List Birth} : batch l = 0 ↔ l = [] := by
  constructor
  · intro eq
    have e := batch_iff.mpr eq
    rw [batch_zero] at e
    exact (Option.some.inj e).symm
  · rintro rfl
    rfl

theorem drawOK (n N : Nat) (s : State) (h : Nat) :
    (drawCode n).eval (three N s.code h) = saved ((decodeBatch h).bind (draw n N s)) := by
  rw [drawCode,chargeOK,batchFoldOK,extractOK]
  unfold segment
  cases e : decodeBatch h with
  | none => simp [saved]
  | some l =>
    have zero : h = 0 ↔ l = [] := by rw [← batch_iff.mp e,batch_nil]
    by_cases empty : h = 0
    · have el := zero.mp empty
      simp [empty,el,draw,guard,saved] <;> rfl
    have ne : l ≠ [] := fun eq => empty (zero.mpr eq)
    by_cases no : s.now.counter = 0
    · simp [no,draw,guard,saved] <;> rfl
    have pos := Nat.pos_of_ne_zero no
    have cond : 0 < s.now.counter ∧ l ≠ [] := ⟨pos,ne⟩
    have pass : (guard (0 < s.now.counter ∧ l ≠ []) : Option Unit) = some () := by
      unfold guard
      rw [ite_eq_left cond]
      rfl
    simp only [no,empty,↓reduceIte,Option.bind_some,draw,pass,bind,pure]
    change saved (((births n N (paid s) false l).bind
      (fun u => some (!l.isEmpty,u))).map Prod.snd) = saved (births n N (paid s) false l)
    cases births n N (paid s) false l <;> rfl

end Machine
end TimeTravelZF.Inaccessible
