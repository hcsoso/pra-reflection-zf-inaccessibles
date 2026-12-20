import TimeTravelZF.CertificateDispatchReturn

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate Launch.BankSeed.Numerals
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000


open Inaccessible.Induction.Transfer.Funded (Model)
open Travel.Agreement Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
open Annotation (counter)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf fieldsAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming mode → serviceMode, small → smallMode
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Refill renaming allowed → receiverAllowed
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming checkEq → checkPrior, inspect → inspectPrior
namespace Mode
variable {t q₀ : Term n} {q : Program 1}

/-- The address and frame checks of the inspector are identical on both sides. -/
def common (p : Program 1) {y : Term n} (e : ArithmeticRow Δ (.eq (.unary p z) y)) :
    ArithmeticRow Δ (.eq (.binary (inspectPrior p) z .zero)
      (.ternary .ifZero (Frozen.addressOf z)
        (.ternary .ifZero (fst (frameOf z)) .zero y) .one)) := by
  let σ : Fin 2 → Term n := Fin.cases z (Fin.cases .zero Fin.elim0)
  have data := ArithmeticRow.project (Δ := Δ) σ 0
  have row := ArithmeticRow.unaryApp .leftCode (.unaryApp .rightCode (.unaryApp .rightCode data))
  have tail := ArithmeticRow.unaryApp .rightCode (.unaryApp .rightCode (.unaryApp .rightCode row))
  exact .ternaryApp .ifZero (.unaryApp .leftCode tail)
    (.ternaryApp .ifZero (.unaryApp .leftCode (.unaryApp .rightCode tail))
      ⟨.equation (.zero σ),fun _ _ => trivial⟩ ((ArithmeticRow.unaryApp p data).eqTrans e))
    (.numeral σ 1)

def inspectEq {p : Program 1} (e : ArithmeticRow Δ (.eq (.unary q z) (.unary p z))) :
    ArithmeticRow Δ (.eq (.binary (inspectPrior q) z .zero) (.binary (inspectPrior p) z .zero)) :=
  (common q e).eqTrans (common p (.refl _)).symmEq

def fallback (k : Nat) (q : Program 1) (e : ArithmeticRow Δ (.eq (.unary flag z) .zero)) :
    ArithmeticRow Δ (.eq (.unary (choose k q) z) (.unary (legacyGate baseline k) z)) := by
  let σ : Fin 1 → Term n := Fin.cases z Fin.elim0
  have row := ArithmeticRow.ternaryApp .ifZero e (.refl (.app (legacyGate baseline k) σ))
    (.refl (.app q σ))
  exact row.eqTrans ⟨zeroBranch _ _,fun d _ => (Slot.safeTrans d _ _).mpr ⟨trivial,trivial⟩⟩

def selected (k : Nat) (q : Program 1) (e : ArithmeticRow Δ (.eq (.unary flag z) .one)) :
    ArithmeticRow Δ (.eq (.unary (choose k q) z) (.unary q z)) := by
  let σ : Fin 1 → Term n := Fin.cases z Fin.elim0
  have row := ArithmeticRow.ternaryApp .ifZero e (.refl (.app (legacyGate baseline k) σ))
    (.refl (.app q σ))
  exact row.eqTrans ⟨succBranch .zero _ _,fun d _ => (Slot.safeTrans d _ _).mpr ⟨trivial,trivial⟩⟩

def onMiss (gt : 3 < slot.arity) (k : Nat) (q : Program 1) :
    Procedure slot Δ (.imp (.eq (.unary flag z) .zero)
      (.imp (prior (choose k q) z) (prior (legacyGate baseline k) z))) :=
  .small gt (.impIntro (.impIntro ((inspectEq (fallback k q
    (.logical (.premise (.succ .zero))))).symmEq.eqTrans (.logical (.premise .zero)))))

end Mode
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
