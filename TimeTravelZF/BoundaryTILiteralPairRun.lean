import TimeTravelZF.BoundaryTILiteralPair
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Literal
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)

open TreeScan.Travel.Agreement
variable {q : Program 3} {i g d : Term n} {o : Nat}

def Pair.program (p : Pair o) : Program 2 :=
  Test.term (p.tree (.var 0) (.var 1))

def Pair.run (p : Pair o) (i g : Term n) :
    Proof Δ (.eq (.binary p.program i g) (p.tree i g)) := by
  have h := Test.termEq (Δ := Δ) (Fin.cases i (Fin.cases g Fin.elim0)) (p.tree (.var 0) (.var 1))
  simp only [Pair.tree,twoObjects,objectCell,pairCtx,objectContext,Inst.expanded,Inst.keyTerm,
    three,TreeScan.terminal,cutCell,clashCell,unaryCell,joinCode,tagTerm,deniedCtx,TreeScan.push,
    Stock.cellTerm,Term.subst_binary,Term.subst_zero,Term.subst_one,numberSubst,formulaSubst] at h
  exact h


def Pair.apply (p : Pair o) (scope : p.body.obj ≤ o)
    (rules : ObjectRules q) (split : Includes splitRule q) (path : Includes (rule p.body) q)
    (bound : Proof Δ (Internal.lower d (.numeral o))) (neg : Proof Δ (head p.body g))
    (l : Proof Δ (present g (formula i 0 p.A)))
    (r : Proof Δ (present g (formula i 0 p.B)))
    (s : Proof Δ (present g (formula i 0 p.C))) :
    Proof Δ (Transfer.checked q d (insert p.body i g (p.tree i (denied p.body i g))) g) := by
  refine applyAt p.body scope bound path rules.cut neg ?_
  refine p.check rules split bound ?_ (presentTail _ l) (presentTail _ r) (presentTail _ s)
  exact (mapTwo .contextMember (.refl _) (mapTwo .nodeCode (.refl (.numeral 8))
    (compile p.body i).symmEq)).eqTrans (presentHead _ _)

end TimeTravelZF.Inaccessible.Induction.Transfer.Literal
