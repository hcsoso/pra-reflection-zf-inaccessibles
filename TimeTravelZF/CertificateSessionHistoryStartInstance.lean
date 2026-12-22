import TimeTravelZF.CertificateSessionHistoryStartSemantic

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template
open Template.Standard (Admissible Populated)
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded Dynamic
open Session.Final (lateIdle)
open TreeScan Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate
variable {m : Nat} {Δ : List (Formula 2)} {w : Term 2} {σ : Slots 2 m}
variable (slot : Slot 2) (D : Session) {G : Ambient Δ w}
set_option maxHeartbeats 420000
set_option pp.maxSteps 120

open ScanTable.FixedLookup.NumberGate.LiteralPass (remainingThree)
open ScanTable.Bridge (NodeFits LaunchFits sameNot threeEq)

open ScanTable.Bridge (source DirectFits sourceEq)
open ScanTable.FixedLookup (noSets directSets)
open ScanTable.FixedLookup.NumberGate (truthAt truthRule registeredTruth)
open ScanTable.FixedBook (full)

open ScanTable.FixedLookup (noSets directSets passSets restoreLaw fixedSites obligation)

open ScanTable.FixedLookup (numbersLaw finalSites remainingLaw reduceNumbers)

open ScanTable.FixedLookup (keysOf)
open ScanTable.FixedLookup.NumberGate (replyLaw fromReply)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Menu (Key)

open ScanTable.FixedLookup.NumberGate (truthAt truthRule registeredTruth sitesWidth Handler removeSites resolved)

open ScanTable.FixedLookup renaming result → remainderHit
open Inaccessible.Induction.Transfer
open ScanTable.FixedLookup (outerMiss)
open ScanTable.FixedLookup.NumberGate (off)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer (ruleAt)

open ScanTable.FixedLookup.NumberGate (Part menu)
open ScanTable.FixedLookup.NumberGate.LiteralPass (exclude)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Menu renaming gate → menuUnary


namespace Launch
variable {t : Slot 2} {Γ : List (Formula m)}

variable {L : HistoryInduction.Language} {U V : Slot 2}

open Uniform.Fields.LaunchLog (frameAt baseAt stackAt journalAt active chosen)

open Pattern (eval)
open Pattern.Standard (sat add sound)
open Uniform.Fields.LaunchLog (reads)
variable {ρ : Fin 2 → Nat}

open Stopping (two)
open Inaccessible.Induction.Transfer.Funded (Model)
open ScanTable.FixedLookup.NumberGate.LiteralPass (tableKey)
variable {l : Nat} {A : Signed.Formula}

namespace Instance
variable (i : Nat) (M : Model) (k : Nat) (init : Program 1) (rest : Program 3)
variable (A : Signed.Formula) (bound : A.arity ≤ l)

def fixedReader : Slot 2 :=
  ⟨(matrixCapacity i M k init rest A bound).width,
    fun _ => RootCode.guardThree .zero,fun _ => .zero⟩

theorem fits : MatrixRoom i M k init rest A bound (fixedReader i M k init rest A bound) :=
  (matrixCapacity i M k init rest A bound).fits _ (Nat.le_refl _)

def good : (fixedReader i M k init rest A bound).Good Δ :=
  fun _ => RootCode.guardThreeOk _

variable (cat : M.catalogue = Volume.bodies (Matrix.book A bound))
variable (τ : Slots 2 (i+2)) (v : Admissible Uniform.hypotheses τ w)
variable (U₀ : Ambient Uniform.hypotheses w) (s : Term 2)

def condition :=
  (fixedReader i M k init rest A bound).form τ (gateAt M k init rest A bound (.var 0))

def code (minor : Term 2) :=
  compose M k init rest bound cat (fits i M k init rest A bound)
    (good i M k init rest A bound) τ v U₀ minor

def certificate (proof : Term 2) :=
  (symbols s).offer (combined i) (Inaccessible.Induction.language k) τ w (U₀.tail 0) proof

theorem individual (minor : Term 2)
    (scanner : eval (two l A.code) s = program (Volume.controller k A bound))
    (physical : reads (two l A.code) (Inaccessible.Induction.language k) w (U₀.tail 0)
      (condition i M k init rest A bound τ) minor) :
    let h := certificate i k τ U₀ s (code i M k init rest A bound cat τ v U₀ minor)
    eval (two l A.code) h.observed = eval (two l A.code) h.expected :=
  correct M k init rest bound cat (fits i M k init rest A bound)
    (good i M k init rest A bound) τ v U₀ s _ minor scanner physical rfl

end Instance
end Launch

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
