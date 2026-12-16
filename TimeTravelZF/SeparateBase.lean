import TimeTravelZF.SeparateHoles

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Separate
open Script.Scan ZF.Bisimulation Lowering Witness
open Source.Family (arg lawP atom comparisonP)
open Source.Schema (selectP selectMatrix liftRaw extract single)
open Source.Skeleton (selectRaw)
open Source.Clause (extend renderP)
local notation "C" => Source.Matrix.cons

variable {a b x y d k : Term n} {xs : Fin 2 → Term n}
variable {p u v g h f l : Program 2} {q : Program 3}

def source := Close.inner Close.sep
def target := renderP source
def shifted := bodyP (renderP (formulaLift.apply₁ source))
def rawProof := selectRaw (.proj 0)

def denial (sc : Proof Δ (fitsAt d (existsCode a)))
    (vEq : Proof Δ (.eq (.app v xs) (rendered (existsCode a))))
    (hEq : Proof Δ (.eq (.app h xs) (rendered (Compare.shifted a)))) :
    Shift Δ xs (goal v) (goal (fixed 10 h)) := by
  have l := Close.singletonEq (fixedEq 8 vEq)
  have r := Close.singletonEq (fixedEq 8 (fixedEq 10 hEq))
  have e := (Compare.liftDenial sc).eqTrans (mapTwo .nodeCode (.refl _)
    ((mapOne (Source.render templates) (Compare.shiftExists a)).eqTrans (renderExists _)))
  exact (mapOne (imageP Commute.targetLift) l).eqTrans
    ((Close.imageOne _).eqTrans ((mapTwo .nodeCode e (.refl _)).eqTrans r.symmEq))

def finishBridge (extra : Program 3) (sc : Proof Δ (fitsAt d a))
    (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (src : Proof Δ (.eq (.app source xs) (existsCode (.unary inside a))))
    (valid : Proof Δ (fitsAt k (existsCode (.unary inside a))))
    (rawOk : Proof Δ (Checked (checker extra) xs rawProof (goal (fixed 10 law)))) :
    Proof Δ (Checked (checker extra) xs Source.Family.separationBase (goal target)) := by
  let z := Term.unary inside a
  have vEq : Proof Δ (.eq (.app target xs) (rendered (existsCode z))) :=
    unaryComp (Source.render templates) _ xs src
  have hEq : Proof Δ (.eq (.app shifted xs) (rendered (Compare.shifted z))) :=
    bodyEq ((unaryComp (Source.render templates) _ xs
      ((unaryComp formulaLift _ xs src).eqTrans (Compare.shiftExists z))).eqTrans (renderExists _))
  have base := bodyEq (vEq.eqTrans (renderExists _))
  have inst := (mapTwo (Commute.targetRename instantiateIndex) hEq (.refl .zero)).eqTrans
    ((Compare.reopen (existsScope valid)).eqTrans base.symmEq)
  have pos := pull rawOk
  exact bridge extra pos (base.eqTrans (interpreted sc e)) inst
    (Witness.cons (shiftExtracted sc e pos) (denial valid vEq hEq))
    rawOk (separationComparison extra sc e)

def base (extra : Program 3) (k a : Term n) (sc : Proof Δ (fitsAt (Ax.limit 7 k) a))
    (rawOk : Proof Δ (Checked (checker extra) (Fin.cases a (Fin.cases k Fin.elim0))
      rawProof (goal (fixed 10 law)))) :
    Proof Δ (Single.rawAt (checker extra) (.binary Source.Family.separationBase a k)
      (Close.goalCtx (.unary Close.sep a))) := by
  let xs : Fin 2 → Term n := Fin.cases a (Fin.cases k Fin.elim0)
  have src := Close.innerEq (Δ := Δ) Close.sep a k
  have valid := liveEq (mapTwo scopedZF (.refl _) (outside a)) (Raise.separation sc)
  have ok := finishBridge extra sc (xs := xs) (.equation (.proj 0 xs)) (src.eqTrans (outside a)) valid rawOk
  have e := Close.singletonEq (fixedEq 8 (unaryComp (Source.render templates) _ xs src))
  exact transport (.refl _) ((mapTwo .nodeCode (renderNeg _) (.refl _)).eqTrans e.symmEq) ok

end TreeScan.Separate

end TimeTravelZF.Aux.Replay.Numeric.Internal
