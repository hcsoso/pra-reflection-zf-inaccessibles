import TimeTravelZF.CertificateEntries

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
variable {n : Nat} {Δ : List (Formula n)} {w a b x y p i : Term n}

def nodeP (x y : Program 3) := nodeCode.apply₂ x y
def binaryP (j : Nat) (x y : Program 3) := nodeP (constNat 3 j) (nodeP x y)
def nilP := nodeCode.apply₂ (.proj 0 : Program 1) (constNat 1 (node 0 0))
def idx := pred.apply₁ (lhs (.proj 1 : Program 3))
def choose (f : Program 1) := ifZero.apply₃ (lhs (.proj 0 : Program 3))
  (f.apply₁ (rhs (.proj 0))) (constNat 3 (node 0 0))
def keyCode := term (Provenance.key (.var (n := 1) 0))
def cell (key : Nat) (f : Program 1) :=
  let matchKey := binaryP 1 (constNat 3 key) (Target.numerals.apply₁ idx)
  let pos := binaryP 2 matchKey (choose f)
  let denied := binaryP 3 pos (constNat 3 (node 0 0))
  nodeP idx (binaryP 3 denied (rhs (.proj 1)))
def fold (key : Nat) (f : Program 1) := Lists.fold nilP (cell key f)
def answers (f : Program 1) := headP.apply₁ ((fold keyCode f).apply₂ entries
  (add.apply₂ (constNat 1 10) (Lists.size.apply₁ entries)))

def row (key i a b : Nat) := TI.impl
  (TI.impl (TI.andCode (node 1 (node key (Target.N i))) a) (node 0 0)) b

theorem cellEq (key : Nat) (f : Program 1) (e : Answers.Entry) (i tail z : Nat) :
    (cell key f).eval (three (entry e) (node (i+1) tail) z) =
      node i (row key i (if e.sign then node 0 0 else f.eval (Fin.cases e.body.code Fin.elim0)) tail) := by
  simp only [cell,nodeP,binaryP,idx,choose,app₂,app₃,app₁,entry,lhsValue,rhsValue,
    project,first₃,second₃,fstNode,sndNode,eval_nodeCode,eval_pred,eval_ifZero,eval_constNat,Nat.add_sub_cancel]
  cases e with
  | mk s B => cases s <;> rfl

theorem keyEq (j : Nat) : term (Provenance.key (.var (n := j+1) 0)) = keyCode := rfl

def Correct (f : Program 1) := ∀ (B : Signed.Formula) (j : Nat),
    f.eval (Fin.cases B.code Fin.elim0) = formula (claim B (.var (n := j+1) 0))

theorem foldEq (f : Program 1) (h : Correct f) (j i : Nat) (xs : List Answers.Entry) :
    (fold keyCode f).eval (two (listCode entry xs) (i+xs.length)) =
      node i (formula (Answers.lookup (Provenance.key (.var (n := j+1) 0))
        (condition (.var 0)) i xs)) := by
  induction xs generalizing i with
  | nil =>
    rw [fold,listCode_nil,Lists.fold_nil,nilP,app₂,eval_nodeCode,eval_constNat]
    rfl
  | cons e xs ih =>
    have prev := ih (i+1)
    unfold fold at *
    rw [listCode_cons,Lists.fold_cons,List.length_cons,show i+(xs.length+1) = i+1+xs.length by omega,
      prev,cellEq,Answers.lookup,row,Target.numeralEq i (j+1),h e.body j]
    cases e with
    | mk s B => cases s <;> rfl

theorem answersEq (f : Program 1) (h : Correct f) (j : Nat) (A : Signed.Formula) :
    (answers f).eval (Fin.cases A.code Fin.elim0) =
      formula (saved A (.var (n := j+1) 0)) := by
  rw [answers,app₁,app₂,entriesEq,app₂,eval_constNat,app₁,entriesEq,Lists.eval_size,
    eval_add,foldEq f h j]
  exact Scan.rightField _ _

end TimeTravelZF.Arithmetic.Certificate.AnswerCode