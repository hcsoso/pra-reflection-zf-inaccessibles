import TimeTravelZF.CertificateSessionGraphRows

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

namespace CounterCall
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

variable {z l A B c C E o : Term n}


open Sequence.Journey (addr)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open Collect.CounterReturn
variable {w : Term n}

def order (k : Nat) (u v w : Term n) :=
  let b := debit (Generate.decode u).board
  let mid := Generate.decode v
  Batch.Mixed.original (issueTravel k mid.log mid.board
    (addr (Collect.CounterReturn.prior w) (Collect.CounterReturn.rep w) (Deduction.Permanent.width k b) (Collect.CounterReturn.prior w)) .one)

def ready (k : Nat) (g u v w : Term n) :=
  let src := Generate.decode u
  let mid := Generate.decode v
  let N := (History.header g).budget
  Formula.conj (Collect.reserve k N src.board w)
    (.conj (Internal.lower N (.unary .succ .one))
    (.conj (Internal.lower mid.grade .one) (IndexedDraw.result k g u v .zero)))

def resultAt (k : Nat) (g u s w : Term n) :=
  let src := Generate.decode u
  let dst := Generate.decode s
  let b := debit src.board
  let N := (History.header g).budget
  let r := Collect.CounterReturn.prior w
  Formula.conj (.eq dst.log (Deduction.Target.savedPage src.log b))
    (.conj (.eq dst.board (Collect.CounterReturn.joined k N src.log src.board w))
    (.conj (.eq dst.grade .one)
      (.eq dst.tape (firstTape k (Series.tapeAt k src.tape .zero 1) r (Collect.CounterReturn.rep w) (Deduction.Permanent.width k b) r))))

def accepted (old : Proof Δ (ready k g u v w)) :
    Proof Δ (Batch.Mixed.guard k (fst g) v (order k u v w)) := by
  let src := Generate.decode u
  let mid := Generate.decode v
  let N := (History.header g).budget
  have cap := Proof.conjLeft (Proof.conjRight old)
  have paid := positiveOf (extendBound cap (incBound (fitOfGap (zeroAdd _))))
  have rows := Proof.conjRight (Proof.conjRight (Proof.conjRight old))
  have ep : Proof Δ (.eq mid.log (Deduction.Target.savedPage src.log (debit src.board))) := .conjLeft rows
  have eb : Proof Δ (.eq mid.board (Return.now k N src.log (debit src.board))) := .conjLeft (.conjRight rows)
  have guard := Cross.transport ep eb (Collect.CounterReturn.guards src.log paid (.conjLeft old))
  have enough := replaceBound guard.full.symmEq (.refl _) cap
  have le := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  have out := travelEq (H := .one) (.refl _) (.refl _) guard
  exact originalOK (.refl v) (.refl _)
    (travelOK (src := Generate.decode v) (cfg := History.header g) out guard enough le)

def landed (old : Proof Δ (ready k g u v w))
    (e : Proof Δ (.eq s (.ternary (Batch.Mixed.machine k) (fst g) v (order k u v w)))) :
    Proof Δ (resultAt k g u s w) := by
  let src := Generate.decode u
  let mid := Generate.decode v
  let N := (History.header g).budget
  have cap := Proof.conjLeft (Proof.conjRight old)
  have paid := positiveOf (extendBound cap (incBound (fitOfGap (zeroAdd _))))
  have rows := Proof.conjRight (Proof.conjRight (Proof.conjRight old))
  have ep : Proof Δ (.eq mid.log (Deduction.Target.savedPage src.log (debit src.board))) := .conjLeft rows
  have eb : Proof Δ (.eq mid.board (Return.now k N src.log (debit src.board))) := .conjLeft (.conjRight rows)
  have guard := Cross.transport ep eb (Collect.CounterReturn.guards src.log paid (.conjLeft old))
  have out := travelEq (H := .one) (.refl _) (.refl _) guard
  have eq := (e.eqTrans (Batch.Mixed.machineEq _ _ _ _)).eqTrans
    ((originalEq (.refl v) (.refl (order k u v w)) k (fst g)).eqTrans (updateEq _ _ _ _))
  have op := (mapOne .pred (leftField out)).eqTrans (predSucc .one)
  have written := Generate.third eq (liveEq op.symmEq (.succNotZero .zero))
  have data := rightField (rightField out)
  have xx := leftField (leftField (leftField data))
  have ss := leftField (rightField (leftField data))
  have yz := rightField (leftField (leftField data))
  have idx := rightField (rightField (leftField data))
  have address := mapTwo .pairCode xx (mapTwo .pairCode yz (mapTwo .pairCode ss idx))
  have tape := (rightField (rightField (rightField (rightField written)))).eqTrans
    (mapTwo (game k).snoc (Proof.conjLeft (.conjRight (.conjRight (.conjRight rows)))) (mapTwo .nodeCode (.refl _) address))
  have key := leftField (leftField (rightField data))
  have marker := rightField (leftField (rightField data))
  have page := leftField (rightField (rightField data))
  have pivot := leftField (rightField (rightField (rightField data)))
  have args := mapTwo .pairCode key (mapTwo .pairCode marker
    (mapTwo .pairCode pivot (mapTwo .pairCode idx yz)))
  have row := leftField (leftField written)
  have gradeEq := leftField (rightField (rightField (rightField written)))
  exact .conjIntro ((leftField row).eqTrans ep)
    (.conjIntro ((rightField row).eqTrans (mapThree (Machine.Trip.pasteCode k) page eb args))
    (.conjIntro (gradeEq.eqTrans (leftField (rightField out))) tape))

def law (k : Nat) (σ : Fin 5 → Term n) :=
  let g := σ 0
  let u := σ 1
  let v := σ 2
  let s := σ 3
  let w := σ 4
  let cmd := order k u v w
  Formula.imp (ready k g u v w)
    (.conj (Batch.Mixed.guard k (fst g) v cmd)
      (.imp (.eq s (.ternary (Batch.Mixed.machine k) (fst g) v cmd)) (resultAt k g u s w)))

def proof (k : Nat) (σ : Fin 5 → Term n) : Proof [] (law k σ) :=
  .impIntro (.conjIntro (accepted (.logical (.premise .zero)))
    (.impIntro (landed (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

set_option linter.unusedSimpArgs false in
theorem lawSub (σ : Fin 5 → Term n) : (law k Term.var).subst σ = law k σ := by
  simp only [law,ready,resultAt,IndexedDraw.result,Formula.subst,guardSub,Term.subst]
  (subst_formulas Collect.reserve Internal.lower SourceBudget.spent)
  all_goals simp only [order,Batch.Mixed.original,Batch.Mixed.delegate,Batch.ordinary,issueTravel,travelTicket,Command.ticket,
    nine,Command.atIndex,Return.history,Agreement.ProofTree.Depth.Ledger.Facts.pt,Env.get,Env.obj,Script.Scan.hd,Script.Scan.tl,
    Action.tag,numberSubst,parts,charge,Command.pointer,companions,controls,chargedBody,Target.body,Target.pair,
    Series.stage,Series.flag,Series.tapeAt,Series.batchAt,Permanent.roof,roofLabel,Target.board,Permanent.tag,
    afterBirth,enlarged,Permanent.glue,Permanent.arrows,Merge.cap,Merge.output,Merge.image,remaining,
    Merge.translated,Merge.count,Travel.size,Permanent.record,raiseAt,
    Collect.CounterReturn.joined,Collect.CounterReturn.keyRecord,Return.joined,
    Return.copied,Return.marker,Return.now,Collect.CounterReturn.tick,Collect.CounterReturn.rep,
    Collect.CounterReturn.prior,History.seriesSubst,Travel.fields,firstTape,Merge.dot,Grid.indices,
    Travel.pair,Generate.decode,History.header,Sequence.Journey.addr,addMove,Source.cell,
    Deduction.Target.savedPage,debit,Deduction.Permanent.width,Command.atDot,Return.tick,Term.subst_one,
    Term.subst_zero,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst,fst,snd]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law k Term.var) < S.arity)
    (σ : Fin 5 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof _ _) bound

end CounterCall
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
