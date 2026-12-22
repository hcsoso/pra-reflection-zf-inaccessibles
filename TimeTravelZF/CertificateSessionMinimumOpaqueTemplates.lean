import TimeTravelZF.CertificateSessionMinimumOpaqueCodes
import TimeTravelZF.CertificateSessionMinimumCandidate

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


namespace Opaque

set_option maxRecDepth 9000
open MinimumFold
open Slot (compiled)
open Scan (cons)
open ScannerCode (fixedP)


open Template (HistoryRow Ambient)
open Template.Standard (Admissible)
open Pattern (Slots)
open AnswerCode (head rest)

/-- One ambient interpretation for both sides of a step. It is allowed
    to depend on the two open variables of the proof template. -/
structure Frame (C : Codes) (P : Scheme) (Ξ : List (Formula 2)) (p : Term 2) (m : Nat) where
  slot : Slot 2
  D : Session
  a : Term m
  table : Term m
  t : Term m
  σ : Slots 2 m
  wide : 3 < slot.arity
  valid : slot.Good Ξ
  env : Admissible Ξ σ (.unary P.width p)
  G : Ambient Ξ (.unary P.width p)
  ctx : Proof Ξ (.eq (G.tail 0) (.unary P.context p))
  claimEq : ∀ {xs s}, C.AtTail slot Ξ xs p s →
    Proof Ξ (.eq (slot.form σ (claim D a table t s.view)) (P.result xs p))

namespace Frame
variable {C : Codes} {P : Scheme} {Ξ : List (Formula 2)} {p x y : Term 2} {m : Nat}
variable (F : Frame C P Ξ p m)

def nilRow (lt : Slot.peak GateCode.fallback < F.slot.arity) :
    HistoryRow P.language Ξ (.unary P.width p) (.unary P.context p) (P.result .zero p) := by
  have h := Legacy.packedNil (Δ := []) F.wide F.D F.a F.table F.t
  exact ((Template.Row.history (h.run F.valid F.env F.G) P.language).context F.ctx).cast
    (F.claimEq (Codes.base F.wide lt))

def stepRow {e : Head} {s : Tail} (one : C.AtHead F.slot Ξ x p e)
    (prior : C.AtTail F.slot Ξ y p s)
    (eq : Proof Ξ (.eq (F.slot.form F.σ (witness F.D F.a F.table F.t e)) (P.witness x p))) :
    HistoryRow P.language Ξ (.unary P.width p) (.unary P.context p) (P.rule x y p) := by
  have h := step (Δ := []) F.wide F.D F.a F.table F.t e s
  exact ((Template.Row.history (h.run F.valid F.env F.G) P.language).context F.ctx).cast
    (Template.pairMove 3 eq (Template.pairMove 3 (F.claimEq prior)
      (F.claimEq (Codes.extend F.wide one prior))))

end Frame

namespace Compile
def x := head (.var (n := 2) 0)
def y := rest (.var (n := 2) 0)
def p := Term.var (n := 2) 1
def nilContext (P : Scheme) (R : Program 2) := [(Candidate.install P R).accepts .zero p]
def consContext (P : Scheme) (R : Program 2) := [(Candidate.install P R).accepts (cons x y) p]

structure Inputs (C : Codes) (P : Scheme) (R : Program 2) (m : Nat) where
  nilFrame : Frame C P (nilContext P R) p m
  width : Slot.peak GateCode.fallback < nilFrame.slot.arity
  consFrame : Frame C P (consContext P R) p m
  e : Head
  s : Tail
  one : C.AtHead consFrame.slot (consContext P R) x p e
  prior : C.AtTail consFrame.slot (consContext P R) y p s
  render : Proof (consContext P R)
    (.eq (consFrame.slot.form consFrame.σ (witness consFrame.D consFrame.a consFrame.table consFrame.t e))
      (P.witness x p))

namespace Inputs
variable {C : Codes} {P : Scheme} {R : Program 2} {m : Nat}
def templates (I : Inputs C P R m) : (Candidate.install P R).Templates :=
  Candidate.templates P R (I.nilFrame.nilRow I.width) (I.consFrame.stepRow I.one I.prior I.render)

def generate (I : Inputs C P R m) (pack : Program 2) (xs z : Term n) :
    let chosen := Candidate.selected (Candidate.check P R) pack xs z
    let params := Candidate.actual (Candidate.check P R) pack xs z
    HistoryRow P.language Δ (.unary P.width params) (.unary P.context params)
      (P.result chosen params) :=
  Candidate.generate (Candidate.check P R) pack P I.templates xs z

end Inputs
end Compile
end Opaque
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
