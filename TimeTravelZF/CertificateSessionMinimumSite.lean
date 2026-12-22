import TimeTravelZF.CertificateSessionMinimumFallback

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

def fields (B : Channels) (f w ctx : Term n) :=
  let ns := Env.nums w
  let c := TreeScan.push (.unary B.receiver .zero)
    (Travel.mapped Ledger.Minimum.entryCode (Grid.indices (hd ns)) (.unary B.parameters .zero))
  Formula.conj (.eq f (.unary B.question .zero)) (.conj (.eq (fst w) (.numeral 2))
    (.conj (.eq ns (TreeScan.push (hd ns) (tl ns))) (.eq ctx c)))

theorem fieldsSub {m : Nat} (σ : Fin n → Term m) (B : Channels) (f w ctx : Term n) :
    (fields B f w ctx).subst σ = fields B (f.subst σ) (w.subst σ) (ctx.subst σ) := by
  simp only [fields,Env.nums,hd,tl,Travel.mapped,Grid.indices,TreeScan.push,Term.numeral,
    fst,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]

def sourceAt (z : Term n) := fst (snd z)
def frameAt (z : Term n) := snd (snd (snd (snd (fst (snd (snd z))))))
def ctxAt (z : Term n) := fst (snd (fst (snd (snd (snd z)))))

def screened (B : Channels) (z : Term n) := fields B (sourceAt z) (frameAt z) (ctxAt z)
def gate (B : Channels) := Inputs.Test.code (screened B (.var (n := 1) 0))

def gateRead (gt : 3 < slot.arity) (B : Channels) (z : Term n) :
    Procedure slot Δ (Gates.relates (screened B z) (.unary (gate B) z)) := by
  have h := Gates.testLaw (Δ := Δ) (by decide : 1 ≠ 3) gt (Fin.cases z Fin.elim0)
    (screened B (.var 0))
    (Inputs.Test.plainOf (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))))
  simp only [screened,fieldsSub,sourceAt,frameAt,ctxAt,fst,snd,Term.subst_unary,Term.subst,Fin.cases_zero] at h
  exact h

def fieldsMove (gt : 3 < slot.arity) (B : Channels) {f w c f' w' c' : Term n}
    (ef : Procedure slot Δ (.eq f f')) (ew : Procedure slot Δ (.eq w w'))
    (ec : Procedure slot Δ (.eq c c')) (h : Procedure slot Δ (fields B f w c)) :
    Procedure slot Δ (fields B f' w' c') := by
  let P := fields B (.var 0) (rise w) (rise c)
  let Q := fields B (rise f') (.var 0) (rise c)
  let R := fields B (rise f') (rise w') (.var 0)
  have p (x : Term n) : P.instantiate x = fields B x w c := by
    simp only [P,Formula.instantiate,fieldsSub,dropRise,Term.subst,Fin.cases_zero]
  have q (x : Term n) : Q.instantiate x = fields B f' x c := by
    simp only [Q,Formula.instantiate,fieldsSub,dropRise,Term.subst,Fin.cases_zero]
  have r (x : Term n) : R.instantiate x = fields B f' w' x := by
    simp only [R,Formula.instantiate,fieldsSub,dropRise,Term.subst,Fin.cases_zero]
  have i := Procedure.changeAt gt P ef (by rw [p]; exact h)
  have j := Procedure.changeAt gt Q ew (by rw [p] at i; rw [q]; exact i)
  rw [← r]
  exact Procedure.changeAt gt R ec (by rw [q] at j; rw [r]; exact j)

def atCall (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (e : Entry) (t : Term n) :
    Procedure slot Δ (.imp (.eq (.unary (gate e.body) (Frozen.callAddress t)) .one)
      (matchesAt e t)) := by
  let z := Frozen.callAddress t
  let Γ := Formula.eq (.unary (gate e.body) z) .one :: Δ
  have h := (gateRead (Δ := Γ) gt e.body z).conjRight.impElim (.logical (.premise .zero))
  exact .impIntro (fieldsMove gt e.body
    (.first lt (.second lt (.small gt (.refl z))))
    (.second lt (.second lt (.second lt (.second lt (.first lt (.second lt (.second lt (.small gt (.refl z)))))))))
    (.first lt (.second lt (.first lt (.second lt (.second lt (.second lt (.small gt (.refl z)))))))) h)

end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
