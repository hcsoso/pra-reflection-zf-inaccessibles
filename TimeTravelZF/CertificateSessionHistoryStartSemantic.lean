import TimeTravelZF.CertificateSessionHistoryStartRender
import TimeTravelZF.CertificateSessionHistoryStartStatic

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

structure MatrixRoom (i : Nat) (M : Model) (k : Nat) (init : Program 1) (rest : Program 3)
    (A : Signed.Formula) (bound : A.arity ≤ l) (t : Slot 2) : Prop where
  static : StaticRoom i M k init rest A bound t
  dynamic : VariableRoom i t
  scan : peak (Volume.controller k A bound) < t.arity
  menu : peak (menuUnary (tableKey M k init rest A bound)) < t.arity

def matrixCapacity (i : Nat) (M : Model) (k : Nat) (init : Program 1) (rest : Program 3)
    (A : Signed.Formula) (bound : A.arity ≤ l) :
    Capacity (MatrixRoom i M k init rest A bound) := by derive_capacity

def gateAt (M : Model) (k : Nat) (init : Program 1) (rest : Program 3)
    (A : Signed.Formula) (bound : A.arity ≤ l) (u : Term m) :=
  off (tableKey M k init rest A bound) u

variable (M : Model) (k : Nat) (init : Program 1) (rest : Program 3)
variable (bound : A.arity ≤ l) (cat : M.catalogue = Volume.bodies (Matrix.book A bound))
variable (fit : MatrixRoom m M k init rest A bound t) (ok : t.Good Uniform.hypotheses)
variable (τ : Slots 2 (m+2)) (v : Admissible Uniform.hypotheses τ w) (U₀ : Ambient Uniform.hypotheses w)

def matrixRow :
    HistoryRow (Inaccessible.Induction.language k) Uniform.hypotheses w (U₀.tail 0)
      (t.form τ (.imp (gateAt M k init rest A bound (.var 0))
        (launchLaw (Volume.controller k A bound) (.var 0) .falsum))) :=
  Row.history ((throughMenu (Volume.controller k A bound) (.var 0) _
    (stopTable M k init rest A bound cat fit.static)).run ok v U₀) _

def compose (minor : Term 2) :=
  Scan.MP.code (t.form τ (gateAt M k init rest A bound (.var 0)))
    (matrixRow M k init rest bound cat fit ok τ v U₀).code minor

/-- The remaining semantic calculation splits into the physical menu
    certificate and the value of the primitive recursive proof builder. -/
theorem correct (s code minor : Term 2)
    (scanner : eval (two l A.code) s = program (Volume.controller k A bound))
    (physical : reads (two l A.code) (Inaccessible.Induction.language k) w (U₀.tail 0)
      (t.form τ (gateAt M k init rest A bound (.var 0))) minor)
    (builder : eval (two l A.code) code =
      eval (two l A.code) (compose M k init rest bound cat fit ok τ v U₀ minor)) :
    let h := (symbols s).offer (combined m) (Inaccessible.Induction.language k) τ w (U₀.tail 0) code
    eval (two l A.code) h.observed = eval (two l A.code) h.expected :=
  proposed τ (Volume.controller k A bound) s code fit.dynamic fit.scan scanner _
    (reads.ofRow (matrixRow M k init rest bound cat fit ok τ v U₀)
      (Uniform.Fields.LaunchLog.inputs bound)) physical builder

end Launch

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
