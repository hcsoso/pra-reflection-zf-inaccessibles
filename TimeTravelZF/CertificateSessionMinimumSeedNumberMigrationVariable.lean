import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationCost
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
set_option maxHeartbeats 90000
namespace AuxFold
open Stopping Coding
open Pattern (eval numeralEval)
open Agree.Paired (port nearSite hitSite farSite output savedProgram)
open Agree.Leaf (saved tokens integerAt)
open TupleCode (binaryEval)
variable {ρ : Fin n → Nat} {m i x : Term n} {X A B : Nat}

def int (head : Bool) (u j a X : Nat) (t : Aux.Num) :=
  Pattern.eval (oneArg X) (integerAt head u j a t)

theorem savedValue {u j a b : Nat} (hu : Pattern.eval ρ m = Coding.pair u j)
    (hi : Pattern.eval ρ i = a) (hx : Pattern.eval ρ x = b)
    (fit : b-(a+1) < (Agree.Leaf.saved u j).length) :
    Pattern.eval ρ (savedProgram m i x) =
      program (scalar ((Agree.Leaf.saved u j).get ⟨b-(a+1),fit⟩)) := by
  have e := Agree.Leaf.splitAt hu
  have q := NumberSaved.savedEq e.1 e.2 (Term.var (n := 1) 0)
  apply Agree.Leaf.emitEq
  have hs : Pattern.eval ρ (.unary .succ i) = a+1 := congrArg Nat.succ hi
  rw [binaryEval,q,binaryEval,hx,hs,eval_sub]
  exact MenuSub.lookup (Agree.Leaf.saved u j) ⟨b-(a+1),fit⟩

theorem farEval {z : Term n} {v : Term 1} (c : Cost d)
    (h : Pattern.eval ρ z = program (scalar v)) (X : Nat) :
    Works ρ (output (port d z .zero) (farSite d)) X
      (Pattern.eval (oneArg X) (Literal.numeral v)) (Pattern.eval (oneArg X) (Literal.numeral v)) := by
  let S := port d z .zero
  have e : Runs ρ (S.code (Slot.marker d)) (argsAt X) (Pattern.eval (oneArg X) v) := by
    refine ⟨scalar v,?_,?_⟩
    · exact (congrArg (Pattern.eval ρ) S.replaceMarker).trans h
    · rfl
  have f := Computes.unary Literal.program c.literal (Computes.call c.large X _ e)
  exact fromOutput c.large f f

theorem variableWorks (c : Cost d) {u j a b : Nat} (hu : Pattern.eval ρ m = Coding.pair u j)
    (hi : Pattern.eval ρ i = a) (hx : Pattern.eval ρ x = b)
    (fit : b+1 ≤ (Agree.Leaf.saved u j).length + (a+1)) (X : Nat) :
    Works ρ (Agree.Paired.variableAt d m i x) X
      (int true u j a X (.var b)) (int false u j a X (.var b)) := by
  let z := Agree.Paired.constant n
  have v : Pattern.eval ρ (Agree.Paired.variableAt d m i x) =
      if a-b = 0 then
        if b-a = 0 then Pattern.eval ρ (output (port d z i) (hitSite d))
        else Pattern.eval ρ (output (port d (savedProgram m i x) .zero) (farSite d))
      else Pattern.eval ρ (output (port d z x) (nearSite d)) := by
    simp only [Agree.Paired.variableAt,ObjectCode.ternaryEval,binaryEval,hx,hi,eval_sub,eval_ifZero]
    rfl
  rcases Nat.lt_trichotomy b a with lt|eq|gt
  · rw [ite_eq_right (by omega : ¬ a-b = 0)] at v
    simp only [int,integerAt,Specialize.term,Specialize.plug,ite_eq_left lt,
      ite_eq_left (by omega : b < a+1),Bool.false_eq_true,↓reduceIte,val,binaryEval,Source.Quote.eval_num]
    rw [← hx]
    exact worksEq v (fromOutput c.large (variableAt z x c X) (variableAt z x c X))
  · rw [eq] at v ⊢
    rw [ite_eq_left (by omega : a-a = 0),ite_eq_left (by omega : a-a = 0)] at v
    simp only [int,integerAt,Specialize.term,Specialize.plug,tokens,Specialize.argument,
      Nat.lt_succ_self,Nat.lt_irrefl,Nat.sub_self,Bool.false_eq_true,↓reduceIte,val,
      List.getElem?_cons_zero,binaryEval,Source.Quote.eval_num]
    exact worksEq v (fromOutput c.large (by rw [← hi]; exact variableAt z i c X)
      (Computes.static _ c.read))
  · rw [ite_eq_left (by omega : a-b = 0),ite_eq_right (by omega : ¬ b-a = 0)] at v
    have e : b-(a+1) < (Agree.Leaf.saved u j).length := by omega
    simp only [int,integerAt,Specialize.term,Specialize.plug,tokens,Specialize.argument,
      ite_eq_right (by omega : ¬ b < a+1),ite_eq_right (by omega : ¬ b < a),
      Bool.false_eq_true,↓reduceIte]
    rw [List.getElem?_eq_getElem e,show b-a = b-(a+1)+1 by omega,List.getElem?_cons_succ,
      List.getElem?_eq_getElem e]
    exact worksEq v (farEval c (savedValue hu hi hx e) X)
end AuxFold
end Step
end Fabric
end NumberSite

end PhysicalLaunch
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded


