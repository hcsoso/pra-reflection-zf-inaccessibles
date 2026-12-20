import TimeTravelZF.CertificateSessionPulseCommands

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
set_option maxHeartbeats 1300000

namespace PairStep
open Deduction Deduction.Permanent Deduction.Permanent.Merge
open History History.Generate History.Generate.Command Launch Launch.BankSeed Launch.BankSeed.Numerals
open Batch Batch.Mixed
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller (liftCommand liftEq)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming keyAt → callKey, waitingAt → awaiting, exclude → noSpecial
open Nested.Shelf (selectedKey note levelAt amountAt historyA historyB)
open Travel.Inputs.Annotation (keyDot markDot)
open Travel.Inputs (Annotation.origin)
open Stopping Script.Scan TreeScan.Travel.Grid
variable {k : Nat} {g s q x y r : Term n}


open TagChoice (pairOrder)

def result (k : Nat) (g v s : Term n) :=
  let src := Generate.decode v
  let dst := Generate.decode s
  let ref := Insertion.roofs k (History.header g) src
  Formula.conj (.eq dst.log ref.log)
    (.conj (.eq dst.board ref.board)
    (.conj (.eq dst.grade src.grade)
    (.conj (.eq dst.tape ref.tape) (SourceBudget.spent src.board dst.board))))

def accepted (entry : Proof Δ (Ordinary.entry (Generate.decode v).board (Travel.Funding.depth x))) :
    Proof Δ (Batch.Mixed.guard k (fst g) v (pairOrder v)) := by
  have hi := fitOfGap (zeroAdd (Δ := Δ) (.numeral k))
  exact originalOK (.refl v) (.refl _) (ChoiceBatch.guard (src := Generate.decode v)
    (cfg := History.header g) (.refl _) (Ordinary.live entry) hi)

def writtenPair (old : Proof Δ (secure k g v)) (next : Proof Δ (secure k g s))
    (entry : Proof Δ (Ordinary.entry (Generate.decode v).board (Travel.Funding.depth x)))
    (e : Proof Δ (.eq s (.ternary (Batch.Mixed.machine k) (fst g) v (pairOrder v)))) :
    Proof Δ (result k g v s) := by
  let src := Generate.decode v
  let dst := Generate.decode s
  let t := issuePair src.board .zero
  have fuel := Ordinary.live entry
  have hi := fitOfGap (zeroAdd (Δ := Δ) (.numeral k))
  have eq := (e.eqTrans (Batch.Mixed.machineEq _ _ _ _)).eqTrans
    ((originalEq (.refl v) (.refl (pairOrder v)) k (fst g)).eqTrans (updateEq _ _ _ _))
  have out := Proof.refl (Δ := Δ) t
  have data := rightField (rightField out)
  have arg := rightField (leftField (rightField data))
  have written := Generate.paired eq (leftField out) (leftField (rightField out))
  have ctrl := rightField (rightField (rightField written))
  have tape : Proof Δ (.eq dst.tape (Series.tapeAt k src.tape .zero 2)) :=
    (rightField ctrl).eqTrans (mapTwo (game k).snoc (.refl _)
      (mapTwo .nodeCode (.refl _) (ChoiceBatch.batchEq arg)))
  have prev := (Proof.conjLeft (Proof.conjLeft old)).eqTrans
    (mapOne .succ (mapTwo .pairCode (.refl _) (Frame.paid fuel)))
  have machine := Series.runEq prev hi 1
  have same := (Proof.conjLeft (Proof.conjLeft next)).symmEq.eqTrans
    ((mapTwo (Machine.replay (Machine.init k) (moves k)) tape (.refl _)).eqTrans machine)
  have rawEq := (predSucc _).symmEq.eqTrans ((mapOne .pred same).eqTrans (predSucc _))
  have log := (pairFields.left _ _).symmEq.eqTrans (leftField rawEq)
  have board := (pairFields.right _ _).symmEq.eqTrans (rightField rawEq)
  have cost := Insertion.pairSpent (src := src) k (History.header g) fuel
  have ctl := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode board))
  exact .conjIntro log (.conjIntro board (.conjIntro (leftField ctrl) (.conjIntro tape
      (.conjIntro ((Proof.conjLeft cost).eqTrans (mapOne .succ (mapOne .leftCode ctl).symmEq))
        ((mapOne .rightCode ctl).eqTrans (Proof.conjRight cost))))))

def law (k : Nat) (σ : Fin 4 → Term n) :=
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let x := σ 3
  Formula.imp (Ordinary.entry (Generate.decode v).board (Travel.Funding.depth x))
    (.conj (Batch.Mixed.guard k (fst g) v (pairOrder v))
      (.imp (secure k g v) (.imp (secure k g s)
        (.imp (.eq s (.ternary (Batch.Mixed.machine k) (fst g) v (pairOrder v)))
          (result k g v s)))))

def proof (k : Nat) : Proof [] (law k Term.var) :=
  .impIntro (.conjIntro (accepted (x := .var 3) (.logical (.premise .zero)))
    (.impIntro (.impIntro (.impIntro (writtenPair (x := .var 3)
      (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
      (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise .zero)))))))

set_option linter.unusedSimpArgs false in
theorem lawSub (σ : Fin 4 → Term n) : (law k Term.var).subst σ = law k σ := by
  simp only [law,Formula.subst,guardSub,secureSub,Term.subst]
  (subst_formulas Ordinary.entry Travel.Funding.depth result SourceBudget.spent)
  all_goals simp only [pairOrder,Batch.Mixed.original,delegate,Batch.ordinary,issuePair,Command.ticket,nine,
    parts,charge,pointer,companions,controls,Travel.pair,Generate.decode,History.header,fst,snd,
    Insertion.roofs,History.pairRow,History.seriesSubst,
    Series.tapeAt,Series.batchAt,Permanent.roof,roofLabel,Target.board,Permanent.tag,chargedBody,
    Target.body,afterBirth,enlarged,Permanent.glue,Permanent.arrows,Target.savedPage,
    addMove,Action.tag,Source.cell,firstTape,Travel.fields,Target.pair,Merge.cap,Merge.output,
    Merge.image,remaining,Merge.translated,Merge.count,Travel.size,numberSubst,Term.subst_zero,Term.subst_one,
    Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst]
  all_goals rfl

def instanceAt (bound : Slot.formulaPeak (law k Term.var) < slot.arity)
    (σ : Fin 4 → Term n) : Procedure slot Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof k) bound

end PairStep
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
