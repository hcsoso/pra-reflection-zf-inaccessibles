import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsNext
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan
open TreeScan.Travel (fst snd pair plus)
open TreeScan.Travel.Agreement hiding project
open TreeScan.Travel.Inputs
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TupleCode (first rest)
open Uniform.Fields.SeedScanner.Sequence (headEq restEq)
open Script.Scan (nonzeroTerm liveEq needLive)
open Descend (arg deny)
open Traversal (choose)
open BodyInduction (twice minusTwo)
open ArityProgram (termArity)
variable {n m : Nat} {Δ : List (Formula n)}
variable {x y z a b c d e i f k s l t h j w u v g r B : Term n} {P : Program 2}
set_option maxRecDepth 7500
set_option maxHeartbeats 650000
set_option pp.maxSteps 140
attribute [local irreducible] Arithmetic.Certificate.program

open ZF.Bisimulation (templates)
open Aux.Replay
def sameRaw (x y : Term n) :
    Proof Δ (.eq (TreeScan.rendered (joinCode 0 x y)) (.unary AuxCode.same (pair x y))) := by
  have e := Rename.translateAtom (Source.atomP templates.equality)
    (Source.atomP templates.membership) 0 (by decide) x y (Δ := Δ)
  let σ : Fin 1 → Term n := Fin.cases (pair x y) Fin.elim0
  have t : Proof Δ (.eq (.unary AuxCode.same (pair x y))
      (.unary TriggerKeys.embedCode (.unary (Source.atomP ZF.Bisimulation.same) (pair x y)))) :=
    unaryComp TriggerKeys.embedCode _ σ (.refl _)
  exact (renderOpen _).eqTrans ((mapOne TriggerKeys.embedCode e).eqTrans t.symmEq)

def raiseSame (j : Term n)
    (room : Rename.Room Δ (.unary AuxCode.same (pair (.unary .succ j) .zero)) r k)
    (d : Proof Δ (.eq (Rename.depth k r) .one)) :
    Proof Δ (.eq (Rename.Target.entry liftIndex (.unary AuxCode.same (pair (.unary .succ j) .zero)) r k)
      (.unary AuxCode.same (pair (.unary .succ (.unary .succ j)) .zero))) := by
  have h := sameRaw (Δ := Δ) (.unary .succ j) .zero
  have e := Rename.Target.atRenderedAtom liftIndex 0 (by decide) _ _ _ _ (room.change h.symmEq)
  have a := Rename.shiftFree (.unary .rightCode k)
    (replaceBound (.refl _) d.symmEq (incBound (fitOfGap (zeroAdd j))))
  have b := (mapThree (underBinders liftIndex) (.refl .zero) d (.refl (.unary .rightCode k))).eqTrans
    (Rename.boundZero liftIndex .zero _)
  exact (Rename.Sync.rewriteTarget liftIndex r k h.symmEq).eqTrans
    (e.eqTrans ((mapOne (Source.render templates) (Elevate.joinMap 0 a b)).eqTrans (sameRaw _ _)))

def repFixed (ht : Proof Δ (NumberLift.term t)) (j : Term n) : Proof Δ (NumberLift.fixed (rep t j)) :=
  NumberLift.obj (NumberLift.both (NumberLift.row _ ht) (NumberLift.atom _ _))

def liftRep (ht : Proof Δ (NumberLift.term t)) (j : Term n) :
    Proof Δ (.eq (.unary LiftNumber.obj (rep t j)) (rep t (.unary .succ j))) := by
  let x := rep t j
  let row := joinCode 5 t .zero
  let body := targetJoin row (.unary AuxCode.same (pair (.unary .succ j) .zero))
  let k := Rename.key x .zero
  let r := Term.unary .pred x
  have fixed := repFixed ht j
  have a := (Object.up fixed).symmEq.eqTrans
    ((Elevate.closed x).eqTrans (mapOne Commute.targetLift fixed))
  let σ : Fin 1 → Term n := Fin.cases x Fin.elim0
  have b := (binaryComp (Commute.targetRename liftIndex) _ _ σ
    (Proof.equation (Δ := Δ) (.proj 0 σ)) (.equation (.zero σ))).eqTrans
    (Commute.launch liftIndex x .zero)
  have h := Rename.initial (Δ := Δ) x .zero
  have l := bodySmaller (Δ := Δ) (.numeral 10) body
  have depth : Proof Δ (.eq (Rename.depth k r) .one) :=
    (h.deeper l).eqTrans (mapOne .succ ((mapTwo .sub (pairFields.left x .zero) (.refl x)).eqTrans (diffSelf x)))
  have f := h.bind l
  have e := (Rename.Target.atRow liftIndex t .zero r k (Δ := Δ)).eqTrans
    (Elevate.joinMap 5 (.refl _) ((mapThree (underBinders liftIndex) (.refl _) depth (.refl _)).eqTrans
      (Rename.boundZero liftIndex .zero _)))
  have u := raiseSame j (f.below (rightSmaller (.numeral 9) row _)) depth
  have v := (Rename.Target.atJoin liftIndex row _ r k f.fits).eqTrans (Elevate.joinMap 9 e u)
  exact a.eqTrans (b.eqTrans ((Rename.Target.atExists liftIndex body x k h.fits).eqTrans (Elevate.tagMap 10 v)))

def raised : Raised := fun i j => liftRep (NumberLift.variableAt i) j

def argsShift (h : Proof Δ (args k d g)) :
    Proof Δ (args k (.unary .succ d) (AddressCode.liftO g)) := raiseArgs raised h

def startArgs (h : Proof Δ (rows k g)) :
    Proof Δ (args k (.numeral 2) (AddressCode.liftO (AddressCode.liftO g))) :=
  argsShift (argsShift (fromRows h))

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
