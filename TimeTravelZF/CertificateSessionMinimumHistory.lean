import TimeTravelZF.CertificateSessionMinimumClose
import TimeTravelZF.CertificateParameterHistory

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

open CommandProof (minimumClause minimumLaw)
open Arithmetic.Certificate
open Template (HistoryRow Ambient)
open Template.Standard (Admissible Populated)
open Pattern (Slots)
variable {m : Nat} {Ξ : List (Formula 2)} {w : Term 2} {σ : Slots 2 m}
variable {L : HistoryInduction.Language}

def testHistory (gt : 3 < slot.arity) (s : Suffix) (t : Term m)
    (ok : slot.Good Ξ) (v : Admissible Ξ σ w) (G : Ambient Ξ w)
    (code : Proof Ξ (.eq (slot.code D.test) (slot.code (Mode.Screen.ordinary D.k (wrapped D.k s))))) :
    HistoryRow L Ξ w (G.tail 0) (slot.form σ (testAt D s t)) := by
  let z := Frozen.callAddress t
  have h : Procedure slot [] (.eq (.unary D.test z) (.unary D.test z)) := .small gt (.refl _)
  exact (Template.Row.history (h.run ok v G) L).cast
    (Template.pairMove 1 (.refl _) (mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode code (.refl _)))))

def closeAt (room : BranchRoom D.k slot)
    (bound : Slot.formulaPeak (MinimumRoute.law Mode.baseline D.k Term.var) < slot.arity)
    (s : Suffix) (routes : Routes D s) (a table t : Term m)
    (ok : slot.Good Ξ) (v : Admissible Ξ σ w) (G : Ambient Ξ w)
    (code : Proof Ξ (.eq (slot.code D.test) (slot.code (Mode.Screen.ordinary D.k (wrapped D.k s)))))
    (h : HistoryRow L Ξ w (G.tail 0) (slot.form σ (claim D a table t s))) :
    HistoryRow L Ξ w (G.tail 0) (slot.form σ (minimumClause D s.next a table t)) := by
  have r := (conclude (Δ := []) room bound s routes a table t).run ok v G
  exact HistoryRow.apply (HistoryRow.apply (Template.Row.history r _) h)
    (testHistory (D := D) room.wide s t ok v G code)

def closeHistory (room : BranchRoom D.k slot)
    (bound : Slot.formulaPeak (MinimumRoute.law Mode.baseline D.k Term.var) < slot.arity)
    (s : Suffix) (routes : Routes D s)
    (ok : slot.Good Ξ) (v : Admissible Ξ σ w) (G : Ambient Ξ w) (u : Populated G)
    (code : Proof Ξ (.eq (slot.code D.test) (slot.code (Mode.Screen.ordinary D.k (wrapped D.k s)))))
    (h : HistoryRow L Ξ (.unary .succ (.unary .succ (.unary .succ w))) (G.up.up.up.tail 0)
      (slot.form (Pattern.extend (Pattern.extend (Pattern.extend σ)))
        (claim D (.var (Fin.succ (Fin.succ 0))) (.var (Fin.succ 0)) (.var 0) s))) :
    HistoryRow L Ξ w (G.tail 0) (slot.form σ (minimumLaw D s.next m)) := by
  unfold minimumLaw
  refine slot.universal ok v u [] ?_
  refine slot.universal ok v.up u.up [] ?_
  refine slot.universal ok v.up.up u.up.up [] ?_
  exact closeAt room bound s routes _ _ _ ok v.up.up.up G.up.up.up code h

/-- The coded catalogue may have arbitrary length. Its validity proof and
    the four finite templates are used by arithmetic list induction. -/
def generated (room : BranchRoom D.k slot)
    (bound : Slot.formulaPeak (MinimumRoute.law Mode.baseline D.k Term.var) < slot.arity)
    (s : Suffix) (routes : Routes D s)
    (ok : slot.Good Ξ) (v : Admissible Ξ σ w) (G : Ambient Ξ w) (u : Populated G)
    (code : Proof Ξ (.eq (slot.code D.test) (slot.code (Mode.Screen.ordinary D.k (wrapped D.k s)))))
    (P : MinimumFold.Scheme) (T : P.Templates) (xs p : Term 2)
    (accept : Proof Ξ (P.accepts xs p))
    (width : Proof Ξ (.eq (.unary P.width p) (.unary .succ (.unary .succ (.unary .succ w)))))
    (contextEq : Proof Ξ (.eq (.unary P.context p) (G.up.up.up.tail 0)))
    (claimEq : Proof Ξ (.eq (P.result xs p)
      (slot.form (Pattern.extend (Pattern.extend (Pattern.extend σ)))
        (claim D (.var (Fin.succ (Fin.succ 0))) (.var (Fin.succ 0)) (.var 0) s)))) :
    HistoryRow P.language Ξ w (G.tail 0) (slot.form σ (minimumLaw D s.next m)) := by
  have h := ((P.generate T accept).cast claimEq).context contextEq
  exact closeHistory room bound s routes ok v G u code
    ⟨h.code, h.check.eqTrans (mapTwo .nodeCode width (.refl _))⟩

end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
