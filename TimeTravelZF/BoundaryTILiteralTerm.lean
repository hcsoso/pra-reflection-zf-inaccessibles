import TimeTravelZF.BoundaryTILiteral
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Literal
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}

open Source.Quote (num)
open Library.Encode (val)

/-- A number binder at depth d is removed. The parameter i is a PRA
variable or expression. Its numeral can have arbitrary length. -/
def plug (d : Nat) (i : Term n) (j : Nat) :=
  if j < d then val (num (.var j))
  else if j = d then numeral i else val (num (.var (j-1)))

def slot (d : Nat) (i w : Term n) (j : Nat) :
    Proof Δ (.eq (project d w (plug d i j))
      (encode (atDepth d (Env.nums (Env.extended true w i)) j))) := by
  by_cases lt : j < d
  · rw [plug,ite_eq_left lt]
    have e := closeEq (Δ := Δ) d (Env.nums w) (.var j)
    simp only [Partial.read,atDepth,lt,ite_true] at e ⊢
    exact e
  rw [plug,ite_eq_right lt]
  by_cases same : j = d
  · subst j
    rw [ite_eq_left rfl,atDepth,ite_eq_right lt,Nat.sub_self]
    exact (protect d i w).eqTrans (mapTwo .nodeCode (.refl _) (Eval.readHead w i).symmEq)
  rw [ite_eq_right same]
  have e := closeEq (Δ := Δ) d (Env.nums w) (.var (j-1))
  have ge : ¬ j-1 < d := by omega
  simp only [Partial.read,atDepth,ge,lt,ite_false] at e ⊢
  rw [show j-d = j-1-d+1 by omega]
  exact e.eqTrans (mapTwo .nodeCode (.refl _) (Eval.readNext w i (j-1-d)).symmEq)

def term (d : Nat) (i : Term n) : Num → Term n
  | .var j => plug d i j
  | .zero => tagTerm 1 .zero
  | .succ a => tagTerm 2 (term d i a)
  | .add a b => joinCode 3 (term d i a) (term d i b)
  | .mul a b => joinCode 4 (term d i a) (term d i b)

def projectTerm (d : Nat) (i w : Term n) (a : Num) :
    Proof Δ (.eq (project d w (term d i a))
      (encode (Partial.read (atDepth d (Env.nums (Env.extended true w i))) a))) := by
  match a with
  | .var j => exact slot d i w j
  | .zero =>
    let ys : Fin 2 → Term n := Fin.cases .zero (Fin.cases (request d (Env.nums w)) Fin.elim0)
    exact (highEq protectSlot zeroSlot _ _).eqTrans (fixedEq 0 (.equation (.zero ys)))
  | .succ a => exact Partial.succEq protectSlot zeroSlot (projectTerm d i w a)
  | .add a b => exact binEq protectSlot zeroSlot false (projectTerm d i w a) (projectTerm d i w b)
  | .mul a b => exact binEq protectSlot zeroSlot true (projectTerm d i w a) (projectTerm d i w b)
termination_by structural a

def termMatch (d : Nat) (i w : Term n) (a : Num) :
    Proof Δ (.eq (project d w (term d i a)) (termLabel d (Env.extended true w i) a)) :=
  (projectTerm d i w a).eqTrans (closeEq d _ a).symmEq

def fill (d : Nat) (i w : Term n) (a : Num) :
    Proof Δ (.eq (project d w (term d i a))
      (.binary fillCode (termLabel (d+1) w a) (request d i))) :=
  (termMatch d i w a).eqTrans (underBinder d i w a).symmEq

end TimeTravelZF.Inaccessible.Induction.Transfer.Literal
