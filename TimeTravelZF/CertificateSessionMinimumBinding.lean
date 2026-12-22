import TimeTravelZF.CertificateSessionMinimumStep
import TimeTravelZF.CertificateSessionMinimumFoldSchema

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
namespace MinimumBody

open Arithmetic.Certificate
open Arithmetic.Certificate.MinimumFold
open Arithmetic.Certificate.Template (HistoryRow Ambient)
open Arithmetic.Certificate.Template.Standard (Admissible)
open Arithmetic.Certificate.Pattern (Slots)
open Arithmetic.Certificate.Scan (cons)
open Arithmetic.Certificate.AnswerCode (head rest)

namespace Binding
variable {P : Scheme} {p x y : Term 2} {Ξ : List (Formula 2)} {σ : Slots 2 n}

/-- Compile the closed empty-suffix rule in the ambient coding context. -/
def nilRow (gt : 3 < slot.arity) (D : Session) (a table t : Term n)
    (ok : slot.Good Ξ) (v : Admissible Ξ σ (.unary P.width p))
    (G : Ambient Ξ (.unary P.width p))
    (ctx : Proof Ξ (.eq (G.tail 0) (.unary P.context p)))
    (nilEq : Proof Ξ (.eq (slot.form σ (claim D a table t empty)) (P.result .zero p))) :
    HistoryRow P.language Ξ (.unary P.width p) (.unary P.context p) (P.result .zero p) :=
  (((Template.Row.history ((nilClaim (Δ := []) gt D a table t).run ok v G) P.language).context ctx).cast nilEq)

def stepRow (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (D : Session) (a table t : Term n) (e : Entry) (s : Suffix)
    (ok : slot.Good Ξ) (v : Admissible Ξ σ (.unary P.width p))
    (G : Ambient Ξ (.unary P.width p))
    (ctx : Proof Ξ (.eq (G.tail 0) (.unary P.context p)))
    (one : Proof Ξ (.eq (slot.form σ (single D a table t e)) (P.witness x p)))
    (prior : Proof Ξ (.eq (slot.form σ (claim D a table t s)) (P.result y p)))
    (next : Proof Ξ (.eq (slot.form σ (claim D a table t (extend e s))) (P.result (cons x y) p))) :
    HistoryRow P.language Ξ (.unary P.width p) (.unary P.context p) (P.rule x y p) := by
  have row := (Template.Row.history ((stepClaim (Δ := []) gt lt D a table t e s).run ok v G) P.language).context ctx
  exact row.cast (Template.pairMove 3 one (Template.pairMove 3 prior next))

def entryRow {e : Entry} (body : RestartAt slot D a table t e)
    (ok : slot.Good Ξ) (v : Admissible Ξ σ (.unary P.width p))
    (G : Ambient Ξ (.unary P.width p))
    (ctx : Proof Ξ (.eq (G.tail 0) (.unary P.context p)))
    (one : Proof Ξ (.eq (slot.form σ (single D a table t e)) (P.witness x p))) :
    HistoryRow P.language Ξ (.unary P.width p) (.unary P.context p) (P.witness x p) :=
  ((Template.Row.history ((singleOfRestart (Δ := []) body).run ok v G) P.language).context ctx).cast one

def atSuffix (T : P.Templates) (D : Session) (a table t : Term n) (s : Suffix)
    (ok : Proof Ξ (P.accepts x p))
    (claimEq : Proof Ξ (.eq (P.result x p) (slot.form σ (claim D a table t s)))) :
    HistoryRow P.language Ξ (.unary P.width p) (.unary P.context p)
      (slot.form σ (claim D a table t s)) :=
  (P.generate T ok).cast claimEq

end Binding
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
