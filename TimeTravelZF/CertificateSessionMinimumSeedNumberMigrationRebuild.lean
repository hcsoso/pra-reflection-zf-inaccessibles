import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationTrees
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
open Agree.Leaf (saved)
open Agree.Paired (terms)
open Numeric (tagEval joinEval)

theorem mkEval {r : Nat} (σ : Fin r → Nat) (v f x c l t : Term r) :
    Pattern.eval σ (TreeScan.node (Cert.header f x v (Cert.pointer c)) l t) =
      mk (Pattern.eval σ v) (Pattern.eval σ f) (Pattern.eval σ x) (Pattern.eval σ c)
        (Pattern.eval σ l) (Pattern.eval σ t) := by
  simp only [mk,pointer,TreeScan.node,Cert.header,Cert.pointer,Cert.details,
    Travel.pair,snd,hd,binaryEval,unaryEval,eval_pairCode,eval_nodeCode]
  rfl

theorem leftEval {r : Nat} (σ : Fin r → Nat) (x : Term r) :
    Pattern.eval σ (lhs x) = leftVal (Pattern.eval σ x) := by
  simp only [lhs,tl,leftVal,unaryEval]
  rfl

theorem rightEval {r : Nat} (σ : Fin r → Nat) (x : Term r) :
    Pattern.eval σ (rhs x) = rightVal (Pattern.eval σ x) := by
  simp only [rhs,tl,rightVal,unaryEval]
  rfl

theorem extendEval {r : Nat} (σ : Fin r → Nat) (b : Bool) (v x : Term r) :
    Pattern.eval σ (Env.extended b v x) = extended b (Pattern.eval σ v) (Pattern.eval σ x) := by
  simp only [Env.extended,extended,binaryEval]
  rfl

theorem rebuildEval {r : Nat} (cost : Cost r) (cap : Budget d) (space : Space k d)
    {m j : Nat} (A : Aux.F) (X a : Nat) (v x c : Term 1)
    (fit : A.num ≤ (Agree.Leaf.saved m j).length + (a+1)) :
    readTree ((terms cost.large).tree space gt (Coding.pair m j) a A) X
      (Pattern.eval (oneArg X) v) (Pattern.eval (oneArg X) x) (Pattern.eval (oneArg X) c) =
    Pattern.eval (oneArg X) (DynamicLift.rebuild (Agree.Leaf.saved m j) (a+1) A v x c) := by
  induction A generalizing a v x c with
  | eq p q =>
    rw [DynamicLift.rebuild,mkEval] <;> try (intros; contradiction)
    refine (atomic cap 0 (model gt).principal (Terms.objectPair p q) X _ _ _).trans ?_
    rw [(objPair p q X).1,Specialize.formula,joinEval,numeralEval,numeralEval]
    rfl
  | mem p q =>
    rw [DynamicLift.rebuild,mkEval] <;> try (intros; contradiction)
    refine (atomic cap 1 (model gt).principal (Terms.objectPair p q) X _ _ _).trans ?_
    rw [(objPair p q X).1,Specialize.formula,joinEval,numeralEval,numeralEval]
    rfl
  | prec p q =>
    rw [DynamicLift.rebuild,mkEval] <;> try (intros; contradiction)
    refine (atomic cap 2 (model gt).principal (Terms.objectPair p q) X _ _ _).trans ?_
    rw [(objPair p q X).1,Specialize.formula,joinEval,numeralEval,numeralEval]
    rfl
  | roof p =>
    rw [DynamicLift.rebuild,mkEval] <;> try (intros; contradiction)
    refine (atomic cap 3 (model gt).principal (Terms.objectOne p) X _ _ _).trans ?_
    rw [(objOne p X).1,Specialize.formula,tagEval,numeralEval]
    rfl
  | bank p =>
    rw [DynamicLift.rebuild,mkEval] <;> try (intros; contradiction)
    refine (atomic cap 4 (model gt).principal (Terms.objectOne p) X _ _ _).trans ?_
    rw [(objOne p X).1,Specialize.formula,tagEval,numeralEval]
    rfl
  | row p q =>
    rw [DynamicLift.rebuild,mkEval] <;> try (intros; contradiction)
    refine (recordAt cap ((terms cost.large).rowAt (Coding.pair m j) a p.code q) X _ _ _).trans ?_
    have e := Numeric.termsEval cost p (u := m) (j := j) (a := a) fit X
    simp only [Terms.rowAt,e.1,scalarEval,Specialize.formula,joinEval,numeralEval]
    rfl
  | numEq p q =>
    rw [DynamicLift.rebuild,mkEval] <;> try (intros; contradiction)
    refine (atomic cap 6 (model gt).subject
      ((terms cost.large).pairAt gt (Coding.pair m j) a p.code q.code) X _ _ _).trans ?_
    have l := Numeric.termsEval cost p (u := m) (j := j) (a := a) (Nat.max_le.mp fit).1 X
    have r := Numeric.termsEval cost q (u := m) (j := j) (a := a) (Nat.max_le.mp fit).2 X
    simp only [Terms.pairAt,combine cap.large l.1 r.1,Specialize.formula,joinEval]
    rfl
  | lt p q =>
    rw [DynamicLift.rebuild,mkEval] <;> try (intros; contradiction)
    refine (atomic cap 7 (model gt).subject
      ((terms cost.large).pairAt gt (Coding.pair m j) a p.code q.code) X _ _ _).trans ?_
    have l := Numeric.termsEval cost p (u := m) (j := j) (a := a) (Nat.max_le.mp fit).1 X
    have r := Numeric.termsEval cost q (u := m) (j := j) (a := a) (Nat.max_le.mp fit).2 X
    simp only [Terms.pairAt,combine cap.large l.1 r.1,Specialize.formula,joinEval]
    rfl
  | neg A ih =>
    rw [DynamicLift.rebuild,mkEval] <;> try (intros; contradiction)
    have f := fit
    refine (unaryAt cap 8 ((terms cost.large).tree space gt (Coding.pair m j) a A) X _ _ _).trans ?_
    have p := treeEval (gt := gt) cost space (m := m) (j := j) A X a f
    rw [p.1,Specialize.formula,tagEval]
    rfl
  | ex A ih =>
    rw [DynamicLift.rebuild,mkEval] <;> try (intros; contradiction)
    have f := fit
    refine (unaryAt cap 10 ((terms cost.large).tree space gt (Coding.pair m j) a A) X _ _ _).trans ?_
    have p := treeEval (gt := gt) cost space (m := m) (j := j) A X a f
    rw [p.1,Specialize.formula,tagEval,← ih _ _ _ _ f,extendEval,leftEval,rightEval,leftEval]
    rfl
  | exN A ih =>
    rw [DynamicLift.rebuild,mkEval] <;> try (intros; contradiction)
    have f : A.num ≤ (Agree.Leaf.saved m j).length + (a+1+1) := by simp only [Aux.F.num] at fit; omega
    refine (unaryAt cap 11 ((terms cost.large).tree space gt (Coding.pair m j) (a+1) A) X _ _ _).trans ?_
    have p := treeEval (gt := gt) cost space (m := m) (j := j) A X (a+1) f
    rw [p.1,Specialize.formula,tagEval,← ih _ _ _ _ f,extendEval,leftEval,rightEval,leftEval]
    rfl
  | conj A B ih it =>
    rw [DynamicLift.rebuild,mkEval] <;> try (intros; contradiction)
    let r := (terms cost.large).tree space gt (Coding.pair m j) a
    refine (joinAt cap (r A) (r B) X _ _ _).trans ?_
    have l := treeEval (gt := gt) cost space (m := m) (j := j) A X a (Nat.max_le.mp fit).1
    have b := treeEval (gt := gt) cost space (m := m) (j := j) B X a (Nat.max_le.mp fit).2
    unfold r
    rw [l.1,b.1,Specialize.formula,joinEval,← ih _ _ _ _ (Nat.max_le.mp fit).1,
      ← it _ _ _ _ (Nat.max_le.mp fit).2,leftEval,leftEval,rightEval,rightEval]
    rfl

end AuxFold.Runtime
end Step
end Fabric
end NumberSite

end PhysicalLaunch
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded


