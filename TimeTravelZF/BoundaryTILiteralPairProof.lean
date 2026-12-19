import TimeTravelZF.BoundaryTILiteralPairRun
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

def Pair.full (p : Pair o) : Program 2 :=
  let a := (bodyCode p.body).apply₁ (.proj 0)
  let ctx := nodeCode.apply₂ (Lowering.fixed 8 a) (.proj 1)
  (applyCode p.body).apply₃ (.proj 0) (.proj 1) (p.program.apply₂ (.proj 0) ctx)

def Pair.fullEq (p : Pair o) (i g : Term n) :
    Proof Δ (.eq (.binary p.full i g) (insert p.body i g (p.tree i (denied p.body i g)))) := by
  let xs : Fin 2 → Term n := Fin.cases i (Fin.cases g Fin.elim0)
  have l : Proof Δ (.eq (.app (.proj 0) xs) i) := .equation (.proj 0 xs)
  have r : Proof Δ (.eq (.app (.proj 1) xs) g) := .equation (.proj 1 xs)
  have code := unaryComp (bodyCode p.body) _ _ l
  have env := binaryComp .nodeCode _ _ xs (fixedEq 8 code) r
  have child := (binaryComp p.program _ _ xs l env).eqTrans (p.run i _)
  exact (ternaryComp (applyCode p.body) _ _ _ xs l r child).eqTrans (Literal.run p.body i g _)

def Pair.law (p : Pair o) (q : Program 3) (i g d : Term n) :=
  Formula.imp (Internal.lower d (.numeral o)) (.imp (head p.body g)
    (.imp (present g (formula i 0 p.A)) (.imp (present g (formula i 0 p.B))
      (.imp (present g (formula i 0 p.C)) (Transfer.checked q d (.binary p.full i g) g)))))

def Pair.prove (p : Pair o) (scope : p.body.obj ≤ o)
    (rules : ObjectRules q) (split : Includes splitRule q) (path : Includes (rule p.body) q)
    (i g d : Term n) : Proof Δ (p.law q i g d) := by
  unfold law
  repeat apply Proof.impIntro
  refine Proof.conjIntro (TreeScan.transport (p.fullEq i g) (.refl _) ?_)
    (WidthScan.change (p.fullEq i g).symmEq (.refl _) ?_)
  · exact .conjLeft (p.apply scope rules split path (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
      (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))
  · exact .conjRight (p.apply scope rules split path (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
      (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))

def Pair.inPRA (p : Pair o) (scope : p.body.obj ≤ o)
    (rules : ObjectRules q) (split : Includes splitRule q) (path : Includes (rule p.body) q) :
    Proof (n := 0) [] (.all (.all (.all (p.law q (.var 2) (.var 1) (.var 0))))) :=
  .allIntro (.allIntro (.allIntro (p.prove scope rules split path _ _ _)))

end TimeTravelZF.Inaccessible.Induction.Transfer.Literal
