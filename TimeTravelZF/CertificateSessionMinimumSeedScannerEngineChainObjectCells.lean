import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainObjectPlan
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenBinder
import TimeTravelZF.CertificateInstanceRaise
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Translation (split leftAt rightAt fromLeft fromRight fromTail fromDeeper)
open Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue extendBound slotBound scopedBy replaceBound)
open ArityProgram (termArity atomArity formulaArity)
open Bounds (inForm inTerm fitsWidth)
open Inaccessible.Induction
open TreeScan.Travel (pair fst snd)
variable {n : Nat} {Δ : List (Formula n)} {m w d v x y a b p q z : Term n}
set_option maxRecDepth 8000
set_option maxHeartbeats 300000
set_option pp.maxSteps 100

open Bounds (combine val field leftField rightField rowStep branch oneChild twoChildren combined fstAt sndAt)

namespace Instantiate
open Arity.Rename (rn)
open Walk (Mode)
variable {k h u i j : Term n} {f : Program 2}

open TreeScan
open Parameter.ScanTable.LaunchCode.ForEngine.Outer.Elevate (room enough small tagMap joinMap)
open Rename.Target (entry)
variable {c r t l g : Term n}

open Template (Row)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SourceProgram.Checked.AllowanceRead (target)
open SeedDenotation (tag)
open RootCut (four)
open ClaimCode.Path.ArithmeticRead.Traverse (five)
open Links (via liftTwo)
open TreeScan.Travel.Inputs
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
attribute [local irreducible] Arithmetic.Certificate.program
set_option maxHeartbeats 450000
variable {o e : Term n}

open NumericOnly (tagEq)
open Arity.TwoLevels (seven)
open ObjectRoom.Instantiate

open Arity.Instance (tr)
open Arity.TwoLevels (Cell guard accepts)
open SeedDescent.DepthFold (Check)
open Arity.Script (item)
variable {r₀ : Term n}
namespace Plan

open SeedDenotation (termProof pairOk)
def Z : Term 7 := .var 0
def D : Term 7 := .var 1
def O : Term 7 := .var 2
def X : Term 7 := .var 3
def Y : Term 7 := .var 4
def K := idx Z
def vary (d : Term n) (e : Proof Δ (.eq x y)) : Proof Δ (.eq (tr x d) (tr y d)) :=
  mapTwo InstanceCode.formulaP e (.refl _)

def cell0 : Cell check 0 := by
  refine cell 0 (cast ?_ ?_ (pairRow (inputs 0) 0 (by decide) O K X Y))
  · exact ((vary D (Shifts.step0 X Y _ _)).eqTrans (Arity.Instance.step0 _ _ D))
  · exact ((vary D (Shifts.step0 X Y _ _)).eqTrans (Arity.Instance.step0 _ _ D))

def cell1 : Cell check 1 := by
  refine cell 1 (cast ?_ ?_ (pairRow (inputs 1) 1 (by decide) O K X Y))
  · exact ((vary D (Shifts.step1 X Y _ _)).eqTrans (Arity.Instance.step1 _ _ D))
  · exact ((vary D (Shifts.step1 X Y _ _)).eqTrans (Arity.Instance.step1 _ _ D))

def cell2 : Cell check 2 := by
  refine cell 2 (cast ?_ ?_ (pairRow (inputs 2) 2 (by decide) O K X Y))
  · exact ((vary D (Shifts.step2 X Y _ _)).eqTrans (Arity.Instance.step2 _ _ D))
  · exact ((vary D (Shifts.step2 X Y _ _)).eqTrans (Arity.Instance.step2 _ _ D))

def cell3 : Cell check 3 := by
  refine cell 3 (cast ?_ ?_ (oneRow (inputs 3) 3 (by omega) O K X))
  · exact ((vary D (Shifts.step3 X _ _)).eqTrans (Arity.Instance.step3 _ D))
  · exact ((vary D (Shifts.step3 X _ _)).eqTrans (Arity.Instance.step3 _ D))

def cell4 : Cell check 4 := by
  refine cell 4 (cast ?_ ?_ (oneRow (inputs 4) 4 (by omega) O K X))
  · exact ((vary D (Shifts.step4 X _ _)).eqTrans (Arity.Instance.step4 _ D))
  · exact ((vary D (Shifts.step4 X _ _)).eqTrans (Arity.Instance.step4 _ D))

def cell5 : Cell check 5 := by
  let h := Bounds.transport (Arity.row X Y) (side 5).conjLeft
  refine cell 5 (cast ?_ ?_ (fiveRow (inputs 5) O K Y (termProof (fst Z) D h)))
  · exact ((vary D (Shifts.step5 X Y _ _)).eqTrans (Arity.Instance.step5 _ _ D))
  · exact ((vary D (Shifts.step5 X Y _ _)).eqTrans (Arity.Instance.step5 _ _ D))

def cell6 : Cell check 6 := by
  let h := Bounds.splitAt (Arity.pair6 X Y) (side 6).conjLeft
  refine cell 6 (cast ?_ ?_ (relRow (inputs 6) 6 (by omega) O K
    (pairOk (termProof (fst Z) D h.conjLeft) (termProof (fst Z) D h.conjRight))))
  · exact ((vary D (Arity.Rename.step6 (pair X Y) _ _)).eqTrans (Arity.Instance.step6 _ _ D))
  · exact ((vary D (Arity.Rename.step6 (pair X Y) _ _)).eqTrans (Arity.Instance.step6 _ _ D))

def cell7 : Cell check 7 := by
  let h := Bounds.splitAt (Arity.pair7 X Y) (side 7).conjLeft
  refine cell 7 (cast ?_ ?_ (relRow (inputs 7) 7 (by omega) O K
    (pairOk (termProof (fst Z) D h.conjLeft) (termProof (fst Z) D h.conjRight))))
  · exact ((vary D (Arity.Rename.step7 (pair X Y) _ _)).eqTrans (Arity.Instance.step7 _ _ D))
  · exact ((vary D (Arity.Rename.step7 (pair X Y) _ _)).eqTrans (Arity.Instance.step7 _ _ D))

def cell8 : Cell check 8 := by
  let h := Bounds.transport (Arity.neg X) (side 8).conjLeft
  refine cell 8 (cast ?_ ?_ (tagRow (inputs 8) 8 (by omega) O K (leftOk K _ h) (rightOk K _ h)
    (pass (o := O) (x := X) (d := D) (p := .var 5) (side 8).conjRight (env 8))))
  · exact ((vary D (Arity.Rename.step8 X _ _)).eqTrans (Arity.Instance.step8 _ D))
  · exact ((vary D (Arity.Rename.step8 X _ _)).eqTrans (Arity.Instance.step8 _ D))

def cell9 : Cell check 9 := by
  let h := Bounds.splitAt (Arity.join X Y) (side 9).conjLeft
  have l : Proof (scope 9) (.conj (accepts check Z D O X (.var 5)) (accepts check Z D O Y (.var 6))) :=
    (side 9).conjRight
  refine cell 9 (cast ?_ ?_ (joinRow (inputs 9) (leftOk K O h.conjLeft) (rightOk K O h.conjLeft)
    (leftOk K O h.conjRight) (rightOk K O h.conjRight)
    (pass l.conjLeft (env 9)) (pass l.conjRight (env 9))))
  · exact ((vary D (Arity.Rename.step9 X Y _ _)).eqTrans (Arity.Instance.step9 _ _ D))
  · exact ((vary D (Arity.Rename.step9 X Y _ _)).eqTrans (Arity.Instance.step9 _ _ D))

def cell10 : Cell check 10 := by
  let h := Bounds.transport (Arity.obj X) (side 10).conjLeft
  refine cell 10 (cast ?_ ?_ (tagRow (inputs 10) 10 (by omega) O K (leftOk K _ h) (rightOk K _ h)
    (pass (o := .unary .succ O) (x := X) (d := D) (p := .var 5) (side 10).conjRight (env 10))))
  · exact ((vary D (Arity.Rename.step10 X _ _)).eqTrans (Arity.Instance.step10 _ D))
  · exact ((vary D (Arity.Rename.step10 X _ _)).eqTrans (Arity.Instance.step10 _ D))

def cell11 : Cell check 11 := by
  let h := Arity.widen (addSucc (fst Z) D).symmEq (Arity.child (side 11).conjLeft)
  refine cell 11 (cast ?_ ?_ (tagRow (inputs 11) 11 (by omega) O K (leftOk K _ h) (rightOk K _ h)
    (pass (o := O) (x := X) (d := .unary .succ D) (p := .var 5) (side 11).conjRight (env 11))))
  · exact ((vary D (Arity.Rename.step11 X _ _)).eqTrans (Arity.Instance.step11 _ D))
  · exact ((vary D (Arity.Rename.step11 X _ _)).eqTrans (Arity.Instance.step11 _ D))

def cells (j : Fin 12) : Cell check j := by
  match j with
  | ⟨0,_⟩ => exact cell0
  | ⟨1,_⟩ => exact cell1
  | ⟨2,_⟩ => exact cell2
  | ⟨3,_⟩ => exact cell3
  | ⟨4,_⟩ => exact cell4
  | ⟨5,_⟩ => exact cell5
  | ⟨6,_⟩ => exact cell6
  | ⟨7,_⟩ => exact cell7
  | ⟨8,_⟩ => exact cell8
  | ⟨9,_⟩ => exact cell9
  | ⟨10,_⟩ => exact cell10
  | ⟨11,_⟩ => exact cell11
  | ⟨_+12,h⟩ => omega
def script : Arity.TwoLevels.Plan check := ⟨cells⟩
end Plan

end Instantiate
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
