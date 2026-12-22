import TimeTravelZF.CertificateSessionMinimumObserved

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
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open History History.Generate History.Generate.Command
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Search (bodyMatches)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested

namespace MinimumBody
open Travel.Agreement Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive
open Track.Batch (noteAt refAt)
open Script.Scan
set_option maxRecDepth 6000

/-- The three body-dependent constants that occur in the minimum gate. -/
structure Channels where
  question : Program 1
  receiver : Program 1
  parameters : Program 1

def row (question receiver parameters args certs f : Term n) :=
  let z := selectedKey args certs f
  let w := Annotation.frame (note z)
  let ns := Env.nums w
  let ctx := TreeScan.push receiver (Travel.mapped Ledger.Minimum.entryCode (Grid.indices (hd ns)) parameters)
  Formula.conj (.eq (Shelf.source z) question) (.conj (.eq (fst w) (.numeral 2))
    (.conj (.eq ns (TreeScan.push (hd ns) (tl ns))) (.eq (savedCtx z) ctx)))

theorem literal (A : Aux.F) (args certs f : Term n) :
    row (Ledger.Minimum.question A) (Ledger.Minimum.receiver A) (Ledger.Minimum.parameters A) args certs f =
      bodyMatches A args certs f := rfl

def hit (B : Channels) (args certs f : Term n) :=
  row (.unary B.question .zero) (.unary B.receiver .zero) (.unary B.parameters .zero) args certs f

theorem hitSub {m : Nat} (σ : Fin n → Term m) (B : Channels) (args certs f : Term n) :
    (hit B args certs f).subst σ = hit B (args.subst σ) (certs.subst σ) (f.subst σ) := by
  simp only [hit,row,Env.nums,hd,tl,Travel.mapped,Grid.indices,Exit.neg,TreeScan.push,Term.numeral,
    fst,snd,Formula.subst,selectedKey,note,noteAt,Links.Cert.pointer,Links.Cert.details,Inputs.pick,
    Exit.pos,Env.get,Annotation.frame,Shelf.source,savedCtx,refAt,Links.sourceF,Links.context,
    Term.subst_binary,Term.subst_unary,Term.subst_zero]
  all_goals rfl

def schema (B : Channels) : Formula 2 := hit B (fst (.var 0)) (snd (.var 0)) (.var 1)
def selector (B : Channels) := Inputs.Test.code (schema B)

def read (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (B : Channels) (args certs f : Term n) :
    Procedure slot Δ (Gates.relates (hit B args certs f)
      (.binary (selector B) (Travel.pair args certs) f)) := by
  let x := Travel.pair args certs
  let y := Term.binary (selector B) x f
  let σ : Fin 2 → Term n := Fin.cases x (Fin.cases f Fin.elim0)
  have h := Gates.testLaw (Δ := Δ) (by decide : 2 ≠ 3) gt σ (schema B)
    (Inputs.Test.plainOf (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))))
  unfold schema at h
  rw [hitSub] at h
  simp only [fst,snd,Term.subst_unary,Term.subst,σ,Fin.cases_zero] at h
  let P := Gates.relates (hit B (.var 0) (rise (snd x)) (rise f)) (rise y)
  let Q := Gates.relates (hit B (rise args) (.var 0) (rise f)) (rise y)
  have p (u : Term n) : P.instantiate u = Gates.relates (hit B u (snd x) f) y := by
    simp only [P,Gates.relates,Formula.instantiate,Formula.subst,hitSub,dropRise,Term.subst_one,
      Term.subst,Fin.cases_zero]
  have q (u : Term n) : Q.instantiate u = Gates.relates (hit B args u f) y := by
    simp only [Q,Gates.relates,Formula.instantiate,Formula.subst,hitSub,dropRise,Term.subst_one,
      Term.subst,Fin.cases_zero]
  have e : Procedure slot Δ (.eq x (Travel.pair args certs)) := .small gt (.refl _)
  have mid := Procedure.changeAt gt P (.first lt e) (by rw [p]; exact h)
  rw [p] at mid
  change Procedure slot Δ (Gates.relates (hit B args certs f) y)
  rw [← q]
  exact Procedure.changeAt gt Q (.second lt e) (by rw [q]; exact mid)

end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
