import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationFormula
import TimeTravelZF.CertificateSessionMinimumSeedNumberAgreeValues
import TimeTravelZF.CertificateSessionMinimumSeedNumberAgreePaired
import TimeTravelZF.CertificateSessionMinimumStandard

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
set_option maxHeartbeats 1600000

namespace Session
variable {D : Session}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming tagged → taggedWord
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming switchAt → selectTag
namespace PhysicalLaunch
variable {d : Nat}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (roofTicket)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode renaming branch → queueBranch
open ScanTable.FixedLookup.NumberGate (fires combine evaluateGate off toGate quiet)
set_option maxRecDepth 8192
set_option pp.maxSteps 150


open History History.Generate History.Generate.Command
open Script.Scan TreeScan.Travel.Grid TreeScan.Travel.Agreement TreeScan.Travel.Agreement.ProofTree Stopping
open Inputs Inputs.Archive Inputs.Archive.Links
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected
variable {i g b l r sz : Term n} {selector rest back : Program 3}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (roofEq)
open TagChoice (pairOrder)
variable {tags : List Nat}

variable {f reply minF minR : Program 3}
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register renaming pack → returnWord
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming rows → seedRows
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy (padLabels)
variable {k : Nat} {p : Program 2} {leaf : Program 3}

open Lowering
open TreeScan.Library.Encode (val)
open Source.Quote (num form)
open TimeTravelZF.Inaccessible.Induction.Transfer
open ScanTable.FixedLookup.NumberGate (args)
namespace NumberSite

open Arithmetic.Certificate
open Migration
namespace Fabric
variable {x y z c h r l o w : Term n}
set_option maxHeartbeats 600000

open DynamicSite (headAt body subtree)
open Migration.Clause (useClause)
variable {N p₀ b₀ log labels tape : Term n}
variable {σ : Fin 7 → Term n}
set_option linter.unusedSimpArgs false

open Pattern (Slots)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Switch
open DynamicSite (model)
open Template (HistoryRow)
open Scan Assembly
variable {S T : Slot 2} {s t : DynamicSite}
variable {L : HistoryInduction.Language} {Γ : List (Formula 2)} {W G : Term 2}
variable {p q : Triple 2} {gt : 3 < d}
namespace Step
namespace AuxFold.Runtime
open Stopping Coding
open Pattern (eval numeralEval consEval)
open TupleCode (binaryEval)
open GroupCode (unaryEval)
variable {A B : DynamicSite} {X V Y C : Nat}

def fields4 (X V Y C : Nat) : Fin 4 → Nat :=
  Fin.cases X (Fin.cases V (Fin.cases Y (Fin.cases C Fin.elim0)))

def feed (X V Y C : Nat) := Terms.assignment X V (Coding.pair Y C)
def readTree (s : DynamicSite) (X V Y C : Nat) := s.proof.eval (feed X V Y C)
def pointer (C : Nat) := Pattern.eval (oneArg C) (Cert.pointer (.var 0))
def leftVal (x : Nat) := Pattern.eval (oneArg x) (lhs (.var 0))
def rightVal (x : Nat) := Pattern.eval (oneArg x) (rhs (.var 0))
def extended (num : Bool) (v x : Nat) :=
  Pattern.eval (Stopping.two v x) (Env.extended num (.var 0) (.var 1))
def mk (v f x c l r : Nat) :=
  Coding.node (Coding.pair f (Coding.pair x (Coding.pair v (pointer c)))) (Coding.pair l r)

theorem selectFields (X V Y C : Nat) :
    selectors.eval (feed X V Y C) = fields4 X V Y C := by
  funext i
  refine Fin.cases rfl (Fin.cases rfl (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)))) i
  · change (leftCode.apply₁ (.proj (n := 3) 2)).eval (feed X V Y C) = Y
    rw [app₁]
    change leftCode.eval (Fin.cases (Coding.pair Y C) Fin.elim0) = _
    rw [eval_leftCode,unpair_pair]
  · change (rightCode.apply₁ (.proj (n := 3) 2)).eval (feed X V Y C) = C
    rw [app₁]
    change rightCode.eval (Fin.cases (Coding.pair Y C) Fin.elim0) = _
    rw [eval_rightCode,unpair_pair]

structure Budget (d : Nat) : Prop where
  large : 4 < d
  inputs : Slot.peaks selectors < d
  broad : ∀ b : Bool, Slot.peak (Test.term (Env.extended b (.var (n := 4) 1)
    (lhs (.var 2)))) < d
  point : Slot.peak (Test.term (Cert.pointer (.var (n := 4) 3))) < d
  lhs2 : Slot.peak (Test.term (lhs (.var (n := 4) 2))) < d
  rhs2 : Slot.peak (Test.term (rhs (.var (n := 4) 2))) < d
  lhs3 : Slot.peak (Test.term (lhs (.var (n := 4) 3))) < d
  rhs3 : Slot.peak (Test.term (rhs (.var (n := 4) 3))) < d

variable (budget4 : Budget d)
include budget4

theorem compileAt {a : Nat} {t : Term 4}
    (z : Computes (pin d A B) ρ (fields4 X V Y C) t a) :
    Runs ρ ((pin d A B).code (compile t)) (feed X V Y C) a := by
  let S := pin d A B
  obtain ⟨p,e,r⟩ := z
  refine ⟨.comp p selectors,?_,?_⟩
  · have no : ¬ S.marked 3 4 := fun m => (Nat.ne_of_lt budget4.large) m.2
    have q := (Pattern.Standard.closed (S.unchanged selectors budget4.inputs) ρ).symm.trans (numeralEval _ _)
    dsimp only [S] at no q
    simp only [compile,Slot.code,ite_eq_right no,Fuel.compose,consEval,numeralEval,e,q]
    rfl
  · rw [Program.eval,selectFields,r]

omit budget4 in
theorem captureAt {a : Nat} {p : Program 3}
    (z : Runs ρ ((pin d A B).code p) (feed X V Y C) a) :
    (Six.specialize d p A.principal A.subject A.proof B.principal B.subject B.proof).eval
      (feed X V Y C) = a := by
  obtain ⟨q,v,z⟩ := z
  have w := Six.eval (d := d) (ρ := ρ) (A := A.principal) (B := A.subject) (C := A.proof)
    (E := B.principal) (F := B.subject) (G := B.proof)
    (numeralEval _ _) (numeralEval _ _) (numeralEval _ _) (numeralEval _ _)
    (numeralEval _ _) (numeralEval _ _) p
  rw [programUnique _ q (w.symm.trans v)]
  exact z

end AuxFold.Runtime
end Step
end Fabric
end NumberSite

end PhysicalLaunch
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded


