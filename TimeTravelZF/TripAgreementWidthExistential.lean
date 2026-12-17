import TimeTravelZF.TripAgreementWidthBoolean

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Match.Width
open Script.Scan Lowering Single ZF.Bisimulation
open Commute (delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)


open TreeScan.Travel.Agreement
variable {s t : Program 2} {z : Params (Term n)} {a b l r : Term n}

open WidthScan.Compiler (rawValid moveRaw recodeForm)
open Source.Matrix (ctxP cons first second liftedProblem child)
open Source.Clause (renderP)
variable {x y c d w : Term n}

def binder (sc : Proof Δ (fitsAt (.unary .succ w) b))
    (prev : Proof Δ (rawValid l (.unary .succ w))) :
    Proof Δ (rawValid (.binary Source.Matrix.binder
      (Compare.state x y (existsCode a) (existsCode b)) l) w) := by
  let i := existsCode a
  let j := existsCode b
  let xs := Compare.call x y i j l
  let A := renderP (bodyP first)
  let B := renderP (bodyP second)
  let H := renderP (bodyP (formulaLift.apply₁ second))
  let grew := cons A (ctxP.apply₂ liftedProblem child)
  have eq := unaryComp (Source.render templates) _ xs
    ((moreEq (Compare.secondFormula (Δ := Δ) x y i j l)).eqTrans (tailEq _ _))
  have fit : WidthScan.Compiler.Selection.Fit Δ xs (.unary .succ w) B :=
    recodeForm eq (WidthScan.Compiler.render sc)
  have live : Proof Δ (Internal.lower (.unary .succ w) .one) := incBound (fitOfGap (zeroAdd _))
  exact WidthScan.Compiler.Emit.witnessAt A ctxP
    (WidthScan.Compiler.Selection.openCell (G := grew) H live fit
      (WidthScan.Compiler.weaken (Compare.childEq x y i j l) (Source.Clause.extend B grew) prev))

def bind (h : Data Δ s t z (existsCode a)) (prev : Proof Δ (goal s t z.down a)) :
    Proof Δ (goal s t z (existsCode a)) := by
  have e := bindEq h.toInfo
  have room := roomChange h.room e.fst e.snd
  exact atEntry e.fst e.snd (Compare.atExists room.toPosition _ _ room.fit)
    (binder (bindChild h).right prev)

end TreeScan.Match.Width
end TimeTravelZF.Aux.Replay.Numeric.Internal
