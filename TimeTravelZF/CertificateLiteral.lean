import TimeTravelZF.CertificateGround

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Assembly
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}


open Coding
def nodeNumeral (i j : Nat) :
    Proof Δ (.eq (.numeral (node i j)) (cons (.numeral i) (.numeral j))) := by
  have h := ground (Δ := Δ) .nodeCode i j
  rw [eval_nodeCode] at h
  exact h.symmEq

def moveExpr (e : Proof Δ (.eq x y)) (h : Proof Δ (expression w y)) :
    Proof Δ (expression w x) :=
  (mapTwo Expression.valid e (.refl _)).eqTrans h

def literalOk (w : Term n) : Proof Δ (expression w (.numeral Base.Equations.literal)) := by
  let f := program (.zero 0)
  have u := nodeNumeral (Δ := Δ) f 0
  have v := (nodeNumeral (Δ := Δ) 0 (node f 0)).eqTrans (mapTwo .nodeCode (.refl _) u)
  have e := (nodeNumeral (Δ := Δ) 1 (node 0 (node f 0))).eqTrans (mapTwo .nodeCode (.refl _) v)
  exact moveExpr e (applicationOk (fixedSymbol (.zero 0)) (nilArgs w))

def unitOk (w : Term n) : Proof Δ (expression w (.numeral TI.unitCode)) := by
  let f := program .succ
  let x := Base.Equations.literal
  have u := nodeNumeral (Δ := Δ) x 0
  have v := (nodeNumeral (Δ := Δ) f (node x 0)).eqTrans (mapTwo .nodeCode (.refl _) u)
  have r := (nodeNumeral (Δ := Δ) 1 (node f (node x 0))).eqTrans (mapTwo .nodeCode (.refl _) v)
  have e := (nodeNumeral (Δ := Δ) 1 (node 1 (node f (node x 0)))).eqTrans (mapTwo .nodeCode (.refl _) r)
  exact moveExpr e (appOne .succ (literalOk w))

def iterBase (b : Nat) (t : Program 2) :
    Proof Δ (.eq (.unary (Target.iterate b t) .zero) (.numeral b)) :=
  (Proof.equation (.recZero (constNat 0 b) t (Fin.elim0 : Fin 0 → Term n))).eqTrans
    (constantAt b Fin.elim0)

def iterStep (b : Nat) (t : Program 2) (i : Term n) :
    Proof Δ (.eq (.unary (Target.iterate b t) (.unary .succ i))
      (.binary t i (.unary (Target.iterate b t) i))) :=
  .equation (.recSucc (constNat 0 b) t (Fin.elim0 : Fin 0 → Term n) i)

end TimeTravelZF.Arithmetic.Certificate.Assembly