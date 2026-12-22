import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainWidePlan
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineDenialLaw
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineLeftFire
import TimeTravelZF.CertificateSessionMinimumSeedNumberSavedRead
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Coding Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 450000


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Template (Row)
open TreeScan Lowering
open Script.Scan (nonzeroTerm liveEq)
open ScannerCode (fixedP)
open Safe (args3 hit apply3)
open Slot (compiled peak)
open ScanTable
namespace Numerics
namespace Eval
variable {S : Slot 2} {p q : Program 3} {x y z a g b u v : Term n}
variable {Γ : List (Formula 2)} {W G A B C U V : Term 2}
set_option pp.maxSteps 120

open ScanTable.LaunchCode.ForEngine.Outer.Evaluation (Ready)
open ScanTable.LaunchCode.ForEngine.Outer.Evaluation (applyZero)
open SourceProgram.Checked (run runOk)
open RootCut (four)
open Safe (probe probeOk)
open Links (added denied cutRead)
open Carry (read wide number)

open Dynamic.Session.PhysicalLaunch.NumberSite
open TreeScan.Travel.Agreement
open TreeScan.Travel.Inputs
open Transfer
open Script.Scan (tl hd)
open TreeScan.Travel (mem memTail memHead)
open Links (minus has)
open Fabric.Agree.Rule (applyAt)
open DynamicSite (Bound wide safe)
open DynamicSite.Callback (production localSlot localGood boundAt)
variable {s t : DynamicSite} {i j k : Nat} {d : Term n}
variable {N I F : Term 2}



variable {w c e f τ l : Term n}

open PathFold.Packed
open Quote (Link)
variable {T : Slot n}

open ClaimCode.Path (raised raiseApp raiseRef vectorCons vectorNil appMove)
open NumberSaved.Action (bin uni raiseBin)
open SeedDenotation (tag arithmetic pair)
open SourceProgram.Checked.AllowanceRead (target)
open Fabric.Agree
open Translation (split)
variable {o j₀ k₀ : Term n}
attribute [local irreducible] Arithmetic.Certificate.program

open Template (pairMove)
open SourceProgram.Checked (AllowanceRead.call)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
variable {m₀ : Nat} {t r₀ : Term 1} {ρ : Fin 1 → Term n}

variable {M : Nat}
open NumberSaved.Action (diag)
open SeedDenotation (boundVar localEq freeEq)

open TreeScan.Travel (fst snd)
open NumberSaved.Action (emit readBack total)
open ChainCode (translate)
variable {μ : Term n}

open Fabric (Triple firstOut secondOut second)
open DynamicSite (model)
variable {p₀ q₀ a₀ b₀ c₀ f₀ y₀ z₀ : Term n}

open Paired.Tape (selectZero selectSucc)
open Paired (variableAt port constant nearSite hitSite farSite savedProgram)

open SeedDescent.DepthFold (Check Contract Blueprint runSub)
open Paired.Tape (subApp)
open PathFold.Packed (Vector.Equal)
variable {r₁ r₂ : Term n} {v₀ v₁ : Fin 9 → Term n}

open SeedDescent.DepthFold.Contract (clause)

open Paired.Tape (renameVar renameBlank renameNext renameBoth)



namespace Wide
open ObjectWalk.DiagonalRead (ones getMark)
open Links (fits fitsEq moveFits)
open Links.Trace (moveLink ground proveBound)
open ObjectRoom.Instantiate (tagMove liftOne liftPair)
open TreeScan.Travel.Agreement.ObjectWalk (atSlot world)
variable {ι : Term n}

open Arity.TwoLevels (Cell guard accepts)
open Arity.Script (item)
open ObjectRoom (valid)
open Links (subFits)
open SeedDenotation (termProof pairOk)
namespace Plan

def cell0 : Cell check 0 := by
  let h := TreeScan.splitBound (Bounds.transport (ObjectRoom.pair0 X Y) (room 0))
  refine cell 0 (cast ?_ (doubleRead (env 0) 0 (by decide)
    (ObjectRoom.bound h.conjLeft) (ObjectRoom.bound h.conjRight)))
  exact (trPair K 0 (Arity.Instance.step0 X Y D)).eqTrans
    (tagMove _ (binMove .pairCode (numeral _ _) (numeral _ _)))

def cell1 : Cell check 1 := by
  let h := TreeScan.splitBound (Bounds.transport (ObjectRoom.pair1 X Y) (room 1))
  refine cell 1 (cast ?_ (doubleRead (env 1) 1 (by decide)
    (ObjectRoom.bound h.conjLeft) (ObjectRoom.bound h.conjRight)))
  exact (trPair K 1 (Arity.Instance.step1 X Y D)).eqTrans
    (tagMove _ (binMove .pairCode (numeral _ _) (numeral _ _)))

def cell2 : Cell check 2 := by
  let h := TreeScan.splitBound (Bounds.transport (ObjectRoom.pair2 X Y) (room 2))
  refine cell 2 (cast ?_ (doubleRead (env 2) 2 (by decide)
    (ObjectRoom.bound h.conjLeft) (ObjectRoom.bound h.conjRight)))
  exact (trPair K 2 (Arity.Instance.step2 X Y D)).eqTrans
    (tagMove _ (binMove .pairCode (numeral _ _) (numeral _ _)))

def cell3 : Cell check 3 := by
  let h := ObjectRoom.bound (Bounds.transport (ObjectRoom.one3 X) (room 3))
  refine cell 3 (cast ?_ (singleRead (env 3) 3 (by decide) (by decide) h))
  exact (trTag K 3 (Arity.Instance.step3 X D)).eqTrans (tagMove _ (numeral _ _))

def cell4 : Cell check 4 := by
  let h := ObjectRoom.bound (Bounds.transport (ObjectRoom.one4 X) (room 4))
  refine cell 4 (cast ?_ (singleRead (env 4) 4 (by decide) (by decide) h))
  exact (trTag K 4 (Arity.Instance.step4 X D)).eqTrans (tagMove _ (numeral _ _))

def cell5 : Cell check 5 := by
  let h := ObjectRoom.bound (Bounds.transport (ObjectRoom.row X Y) (room 5))
  let a := termProof (fst Z) D (Bounds.transport (Arity.row X Y) (side 5).conjLeft)
  refine cell 5 (cast ?_ (rowRead (env 5) (Instancing.raiseOk _ K a) h))
  exact (trPair K 5 (Arity.Instance.step5 X Y D)).eqTrans (tagMove _ (binMove .pairCode (.refl _) (numeral _ _)))

def cell6 : Cell check 6 := by
  let h := Bounds.splitAt (Arity.pair6 X Y) (side 6).conjLeft
  let t := pairOk (termProof (fst Z) D h.conjLeft) (termProof (fst Z) D h.conjRight)
  exact cell 6 (cast (trTag K 6 (Arity.Instance.step6 X Y D))
    (arithmeticRead (env 6) 6 (by decide) (by decide) (Instancing.raiseOk _ K t) O))

def cell7 : Cell check 7 := by
  let h := Bounds.splitAt (Arity.pair7 X Y) (side 7).conjLeft
  let t := pairOk (termProof (fst Z) D h.conjLeft) (termProof (fst Z) D h.conjRight)
  exact cell 7 (cast (trTag K 7 (Arity.Instance.step7 X Y D))
    (arithmeticRead (env 7) 7 (by decide) (by decide) (Instancing.raiseOk _ K t) O))

def cell8 : Cell check 8 := by
  let h := Bounds.transport (Arity.neg X) (side 8).conjLeft
  let r := Bounds.transport (ObjectRoom.neg X) (room 8)
  exact cell 8 (cast (trTag K 8 (Arity.Instance.step8 X D)) (taggedRead (env 8) 8 (by decide)
    (good (z := Z) h) (pass (d := D) (r₁ := .var 5) (side 8).conjRight (env 8) r)))

def cell9 : Cell check 9 := by
  let h := Bounds.splitAt (Arity.join X Y) (side 9).conjLeft
  let r := Bounds.splitAt (ObjectRoom.join X Y) (room 9)
  have l : Proof (scope 9) (.conj (accepts check Z D O X (.var 5)) (accepts check Z D O Y (.var 6))) :=
    (side 9).conjRight
  exact cell 9 (cast (trPair K 9 (Arity.Instance.step9 X Y D)) (joinRead (env 9)
    (good (z := Z) h.conjLeft) (good (z := Z) h.conjRight)
    (pass l.conjLeft (env 9) r.conjLeft) (pass l.conjRight (env 9) r.conjRight)))

def cell10 : Cell check 10 := by
  let h := Bounds.transport (Arity.obj X) (side 10).conjLeft
  let r := ObjectRoom.child (room 10)
  exact cell 10 (cast (trTag K 10 (Arity.Instance.step10 X D)) (binderRead (env 10)
    (good (z := Z) h) (pass (d := D) (r₁ := .var 5) (side 10).conjRight (env 10) r)))

def cell11 : Cell check 11 := by
  let h := Arity.widen (addSucc (fst Z) D).symmEq (Arity.child (side 11).conjLeft)
  let r := Bounds.transport (ObjectRoom.num X) (room 11)
  exact cell 11 (cast (trTag K 11 (Arity.Instance.step11 X D)) (taggedRead (env 11) 11 (by decide)
    (good (z := Z) h) (pass (d := .unary .succ D) (r₁ := .var 5) (side 11).conjRight (env 11) r)))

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

end Wide
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
