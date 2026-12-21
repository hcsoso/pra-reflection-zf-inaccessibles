import TimeTravelZF.CertificateSessionPreserveLink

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

namespace LinkCall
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

def expandTrip (k : Nat) :
    Proof Δ (.eq (.binary (Command.expandCode k) v (askTrip x z z j .one))
      (issueTravel k (Generate.decode v).log (Generate.decode v).board (addr x z z j) .one)) := by
  let w := askTrip x z z j (.one : Term n)
  have op : Proof Δ (.eq (Generate.opcode w) (.unary .succ .one)) := pairFields.left _ _
  have arg : Proof Δ (.eq (Generate.raw w) (addr x z z j)) := rightField (pairFields.right _ _)
  have gr : Proof Δ (.eq (Generate.grade w) .one) := leftField (pairFields.right _ _)
  have lo := (mapOne .pred op).eqTrans (predSucc _)
  exact (Command.expandEq k v w).eqTrans ((chooseRight (liveEq op.symmEq (.succNotZero .one)) _ _).eqTrans
    ((chooseRight (liveEq lo.symmEq (.succNotZero .zero)) _ _).eqTrans
      ((mapThree (travelCode k) (.refl v) arg gr).eqTrans (travelCodeEq _ _ _ _))))

def resultAt (k : Nat) (g v s x z u j l A B c C E : Term n) :=
  let dst := Generate.decode s
  let ref := Insertion.callRow k (History.header g) (Generate.decode v) x z u j l A B c C E
  Formula.conj (.eq dst.log ref.log)
    (.conj (.eq dst.board ref.board)
    (.conj (.eq dst.grade .one) (.eq dst.tape ref.tape)))

def accepted (old : Proof Δ (LinkCarry.holds k g v x z u j l A B c C E))
    (credit : Proof Δ (Internal.lower c (.unary .succ .one))) :
    Proof Δ (Batch.Mixed.guard k (fst g) v (TagChoice.callOrder k v (askTrip x z z j .one))) := by
  have pos := positiveOf (extendBound credit (incBound (fitOfGap (zeroAdd .one))))
  have link := ChoiceBatch.unpack (Proof.conjRight old)
  have guard := link.guards pos
  have enough := replaceBound (Reserve.amount l A c C).symmEq (.refl _) credit
  have le := Proof.conjLeft old
  have out := (expandTrip (v := v) (x := x) (z := z) (j := j) k).eqTrans (travelEq (.refl _) (.refl _) guard)
  exact originalOK (.refl v) (.refl _)
    (travelOK (src := Generate.decode v) (cfg := History.header g) out guard enough le)

def landed (old : Proof Δ (LinkCarry.holds k g v x z u j l A B c C E))
    (credit : Proof Δ (Internal.lower c (.unary .succ .one)))
    (e : Proof Δ (.eq s (.ternary (Batch.Mixed.machine k) (fst g) v (TagChoice.callOrder k v (askTrip x z z j .one))))) :
    Proof Δ (resultAt k g v s x z u j l A B c C E) := by
  have pos := positiveOf (extendBound credit (incBound (fitOfGap (zeroAdd .one))))
  have link := ChoiceBatch.unpack (Proof.conjRight old)
  have guard := link.guards pos
  have out := (expandTrip (v := v) (x := x) (z := z) (j := j) k).eqTrans (travelEq (.refl _) (.refl _) guard)
  have eq := (e.eqTrans (Batch.Mixed.machineEq _ _ _ _)).eqTrans
    ((originalEq (.refl v) (.refl (TagChoice.callOrder k v (askTrip x z z j .one))) k (fst g)).eqTrans (updateEq _ _ _ _))
  have op := (mapOne .pred (leftField out)).eqTrans (predSucc .one)
  have written := Generate.third eq (liveEq op.symmEq (.succNotZero .zero))
  have data := rightField (rightField out)
  have xx := leftField (leftField (leftField data))
  have ss := leftField (rightField (leftField data))
  have yz := rightField (leftField (leftField data))
  have idx := rightField (rightField (leftField data))
  have address := mapTwo .pairCode xx (mapTwo .pairCode yz (mapTwo .pairCode ss idx))
  have tape := (rightField (rightField (rightField (rightField written)))).eqTrans
    (mapTwo (game k).snoc (.refl _) (mapTwo .nodeCode (.refl _) address))
  have key := leftField (leftField (rightField data))
  have marker := rightField (leftField (rightField data))
  have page := leftField (rightField (rightField data))
  have pivot := leftField (rightField (rightField (rightField data)))
  have args := mapTwo .pairCode key (mapTwo .pairCode marker
    (mapTwo .pairCode pivot (mapTwo .pairCode idx yz)))
  have row := leftField (leftField written)
  have gradeEq := leftField (rightField (rightField (rightField written)))
  exact .conjIntro (leftField row)
    (.conjIntro ((rightField row).eqTrans (mapThree (Machine.Trip.pasteCode k) page (.refl _) args))
    (.conjIntro (gradeEq.eqTrans (leftField (rightField out))) tape))

def law (k : Nat) (σ : Fin 13 → Term n) :=
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let x := σ 3
  let z := σ 4
  let u := σ 5
  let j := σ 6
  let l := σ 7
  let A := σ 8
  let B := σ 9
  let c := σ 10
  let C := σ 11
  let E := σ 12
  let cmd := (TagChoice.callOrder k v (askTrip x z z j .one))
  Formula.imp (LinkCarry.holds k g v x z u j l A B c C E)
    (.imp (Internal.lower c (.unary .succ .one))
    (.conj (Batch.Mixed.guard k (fst g) v cmd)
      (.imp (.eq s (.ternary (Batch.Mixed.machine k) (fst g) v cmd))
        (resultAt k g v s x z u j l A B c C E))))

def proof (k : Nat) (σ : Fin 13 → Term n) : Proof [] (law k σ) :=
  .impIntro (.impIntro (.conjIntro (accepted (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))) (.impIntro (landed (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))

set_option linter.unusedSimpArgs false in
theorem lawSub (σ : Fin 13 → Term n) : (law k Term.var).subst σ = law k σ := by
  simp only [law,LinkCarry.holds,resultAt,Formula.subst,guardSub,Term.subst]
  (subst_formulas ChoiceBatch.linked TagChoice.callOrder askTrip Internal.lower)
  all_goals simp only [Insertion.callRow,History.returned,Travel.fields,Merge.output,firstTape,
    Merge.dot,Grid.indices,Travel.pair,Generate.decode,History.header,Sequence.Journey.addr,
    addMove,Source.cell,Command.ticket,Batch.Mixed.original,Action.tag,fst,snd,Formula.subst,Term.subst_one,Term.subst_zero,
    Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law k Term.var) < S.arity)
    (σ : Fin 13 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof _ _) bound

end LinkCall
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded