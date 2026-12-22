import TimeTravelZF.CertificateSessionMinimumLegacy
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 4000000

namespace Session
variable {D : Session}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (modeAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared (skipped)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open Mode.Screen
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Routing (emitSelected updateSelected)
namespace MinimumBody
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection

open CommandProof (advances)
open Arithmetic.Certificate
open History.Generate (triple)

namespace Legacy

def binary (f : Program 3) : Program 2 := f.apply₃ (.proj 0) (.proj 1) (.zero 2)
def liftTest (v : Program 2) : Program 3 := v.apply₂ (.proj 0) (.proj 1)
def chooseNext (v : Program 2) (f g : Program 3) := Program.ifOne (liftTest v) f g

def binaryEq (f : Program 3) (a t : Term n) :
    ArithmeticRow Δ (.eq (.binary (binary f) a t) (.ternary f a t .zero)) := by
  let σ : Fin 2 → Term n := Fin.cases a (Fin.cases t Fin.elim0)
  exact .ternaryApp f (.project σ 0) (.project σ 1) (.numeral σ 0)

/-- Only the wrappers and the selector are unfolded. The two output
    programs may be markers for arbitrary ternary symbols. -/
def chooseEq (v : Program 2) (f g : Program 3) (a t : Term n) :
    ArithmeticRow Δ (.eq (.binary (binary (chooseNext v f g)) a t)
      (Gates.select (.binary v a t) (.binary (binary f) a t) (.binary (binary g) a t))) := by
  let σ := triple a t .zero
  exact (binaryEq _ a t).eqTrans (Gates.selection
    (ArithmeticRow.binaryApp v (.project σ 0) (.project σ 1))
    (binaryEq f a t).symmEq (binaryEq g a t).symmEq)

def packedEntry (b : Channels) (f r : Program 3) : Entry := ⟨b,binary f,r⟩
def packedSuffix (u : Program 1) (f r : Program 3) : Suffix := ⟨u,binary f,r⟩
def prepend (u : Program 1) (b : Channels) (f r : Program 3)
    (tail : Program 1) (g q : Program 3) :=
  packedSuffix (Program.ifOne u (constNat 1 1) tail) (chooseNext (virtual b) f g)
    (Program.ifOne (physical b) r q)

def packedStep (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (D : Session) (a table t : Term n) (u : Program 1) (b : Channels) (f r : Program 3)
    (tail : Program 1) (g q : Program 3) :
    Procedure slot Δ (.imp (witness D a table t u (packedEntry b f r))
      (.imp (claim D a table t (packedSuffix tail g q))
        (claim D a table t (prepend u b f r tail g q)))) :=
  stepVia gt lt D a table t u (packedEntry b f r) (packedSuffix tail g q)
    (binary (chooseNext (virtual b) f g)) (chooseEq (virtual b) f g a t)

def packedNil (gt : 3 < slot.arity) (D : Session) (a table t : Term n) :
    Procedure slot Δ (claim D a table t (packedSuffix GateCode.fallback (.zero 3) (.zero 3))) :=
  .impIntro (.impIntro (.impIntro (.impIntro (.small gt (.refl _)))))

end Legacy
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
