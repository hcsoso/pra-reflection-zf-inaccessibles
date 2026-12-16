import TimeTravelZF.RoofCeiling

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Birth
open Script.Scan Grid
variable {s N g h x y t a b c d i j r u v : Term n}

namespace Code
def board := rightCode.apply₁ (Program.proj (n := 3) 1)
def dots := leftCode.apply₁ board
def graph := leftCode.apply₁ (rightCode.apply₁ board)
def ctl := rightCode.apply₁ (rightCode.apply₁ board)
def budget := leftCode.apply₁ ctl
def pin := rightCode.apply₁ ctl
def base := leftCode.apply₁ (Program.proj (n := 3) 2)
def count := rightCode.apply₁ (Program.proj (n := 3) 2)
def no := constNat 3 0
def yes := constNat 3 1
def test (ce : Program 3) : Program 3 :=
  ifLt no count
    (ifLt base (Lists.size.apply₁ dots)
      (ifLt no (ce.apply₃ dots (rightCode.apply₁ graph) base)
        (ifLt no budget yes no) no) no) no
def checkPin : Program 3 :=
  ifOne budget (ifZero.apply₃ pin yes
    (Lists.member.apply₂ (rightCode.apply₁ graph) (pairCode.apply₂ base (pred.apply₁ pin)))) yes
def prepare : Program 3 :=
  let a := leftCode.apply₁ (Program.proj (n := 3) 1)
  let c := ifOne budget (pairCode.apply₂ (.proj 0) (succ.apply₁ base))
    (pairCode.apply₂ (pred.apply₁ budget) pin)
  pairCode.apply₂ a (pairCode.apply₂ dots (pairCode.apply₂ graph c))
end Code

def args (N s x k : Term n) := input N s (pair x k)
def top (s x : Term n) := pair x (.unary .pred (pin s))
variable {k : Term n}

structure Fields (Δ : List (Formula n)) (N s x k : Term n) where
  length : Proof Δ (.eq (.app Code.count (args N s x k)) k)
  start : Proof Δ (.eq (.app Code.base (args N s x k)) x)
  ds : Proof Δ (.eq (.app Code.dots (args N s x k)) (dots s))
  down : Proof Δ (.eq (.app (rightCode.apply₁ Code.graph) (args N s x k)) (below s))
  budget : Proof Δ (.eq (.app Code.budget (args N s x k)) (amount s))
  pointer : Proof Δ (.eq (.app Code.pin (args N s x k)) (pin s))

def projections (N s x k : Term n) : Fields Δ N s x k := by
  let ys := args N s x k
  have st : Proof Δ (.eq (.app (.proj 1) ys) s) := .equation (.proj 1 ys)
  have data : Proof Δ (.eq (.app (.proj 2) ys) (pair x k)) := .equation (.proj 2 ys)
  have now := unaryComp .rightCode _ ys st
  have rest := unaryComp .rightCode _ ys now
  have ctl := unaryComp .rightCode _ ys rest
  exact ⟨secondField data,firstField data,unaryComp .leftCode _ ys now,
    unaryComp .rightCode _ ys (unaryComp .leftCode _ ys rest),
    unaryComp .leftCode _ ys ctl,unaryComp .rightCode _ ys ctl⟩

def positiveAt {p : Program 3} {ys : Fin 3 → Term n}
    (e : Proof Δ (.eq (.app p ys) a)) (h : Proof Δ (nonzeroTerm a)) :
    Proof Δ (.eq (.app (Program.sub.apply₂ p Code.no) ys) (.unary .succ (.unary .pred a))) :=
  ((binaryComp .sub _ _ ys e (numeralEquation ys 0)).eqTrans
    (subZero _)).eqTrans (.impElim (zeroCases _) h)

def admissible (N : Term n) (h : DrawReady Δ s x) (pos : Proof Δ (nonzeroTerm k)) :
    Proof Δ (.eq (.app (Code.test ceilings) (args N s x k)) .one) := by
  let ys := args N s x k
  have f := projections (Δ := Δ) N s x k
  have bound := diffLive h.base
  have inside := (binaryComp .sub _ _ ys (unaryComp Lists.size _ ys f.ds) f.start).eqTrans
    (Proof.impElim (zeroCases _) bound)
  have ce := ternaryComp ceilings _ _ _ ys f.ds f.down f.start
  exact takeSucc _ _ _ ys (positiveAt f.length pos)
    (takeSucc _ _ _ ys inside (takeSucc _ _ _ ys (positiveAt ce h.ceiling)
      (takeSucc _ _ _ ys (positiveAt f.budget h.available) (oneEq ys))))

def allowed (N k : Term n) (h : Proof Δ (permits s x)) :
    Proof Δ (.eq (.app Code.checkPin (args N s x k)) .one) := by
  let ys := args N s x k
  have f := projections (Δ := Δ) N s x k
  let P := Formula.eq (amount s) .one
  refine Orient.split P ?_ ?_
  · have ok : Proof (P :: Δ) P := assumeEq
    have rule := Proof.impElim (PRA.under _ h) ok
    refine Orient.selectYes ((PRA.under _ f.budget).eqTrans ok) ?_
    refine Orient.split (.eq (pin s) .zero) ?_ ?_
    · exact takeZero _ _ _ ys ((PRA.under _ (PRA.under _ f.pointer)).eqTrans assumeEq) (oneEq ys)
    · have live : Proof (nonzeroTerm (pin s) :: P :: Δ) (nonzeroTerm (pin s)) := .logical (.premise .zero)
      have member := Proof.impElim (PRA.under _ rule) live
      have ptr := PRA.under (nonzeroTerm (pin s)) (PRA.under P f.pointer)
      have test := binaryComp Lists.member _ _ ys (PRA.under _ (PRA.under _ f.down))
        (binaryComp .pairCode _ _ ys (PRA.under _ (PRA.under _ f.start)) (unaryComp .pred _ ys ptr))
      exact takeSucc _ _ _ ys (ptr.eqTrans (.impElim (zeroCases _) live)) (test.eqTrans member)
  · have neg : Proof (P.neg :: Δ) P.neg := .logical (.premise .zero)
    exact Orient.selectNo (p := Code.budget)
      (.impIntro (.impElim (PRA.under _ neg)
        ((PRA.under _ (PRA.under _ f.budget.symmEq)).eqTrans assumeEq))) (oneEq ys)

end TreeScan.Travel.Birth

end TimeTravelZF.Aux.Replay.Numeric.Internal
