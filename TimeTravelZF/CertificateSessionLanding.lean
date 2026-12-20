import TimeTravelZF.CertificateSessionTicket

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

namespace Landing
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


def landedAt (k : Nat) (g v s t : Term n) :=
  let z := callKey t
  let a := Nested.Shelf.note z
  let dst := Generate.decode s
  let ref := Insertion.callRow k (History.header g) (Generate.decode v)
    (keyDot a) (markDot a) (Nested.Shelf.saved z) (Travel.Inputs.Annotation.origin a)
    (levelAt z) (Nested.Shelf.first z) (Nested.Shelf.second z) (amountAt z) (historyA z) (historyB z)
  Formula.conj (.eq dst.log ref.log) (.conj (.eq dst.board ref.board)
    (.conj (.eq dst.grade .one) (.eq dst.tape ref.tape)))

def arrived (old : Proof Δ (source k g v table t))
    (e : Proof Δ (.eq s (.ternary (Batch.Mixed.machine k) (fst g) v (ticket k g v t)))) :
    Proof Δ (landedAt k g v s t) := by
  let z := callKey t
  have entry := Nested.Shelf.select (Proof.conjLeft old) (Proof.conjLeft (Proof.conjRight old))
  have detail := Nested.denial (Proof.conjLeft entry)
  have page := Proof.conjRight (Proof.conjRight (Proof.conjRight detail))
  have credit : Proof Δ (Internal.lower (amountAt z) (.unary .succ .one)) :=
    extendBound (Nested.surplus (.conjLeft entry)) (incBound (incBound (fitOfGap (zeroAdd _))))
  have link := ChoiceBatch.unpack (Proof.conjLeft (Proof.conjRight page))
  have pos := positiveOf (extendBound credit (incBound (fitOfGap (zeroAdd .one))))
  have guard := link.guards pos
  have out := travelEq (L := .one) (H := .one) (t := Sequence.Journey.addr (keyDot (Nested.Shelf.note z)) (markDot (Nested.Shelf.note z)) (markDot (Nested.Shelf.note z)) (Travel.Inputs.Annotation.origin (Nested.Shelf.note z))) (.refl _) (.refl _) guard
  have eq := (e.eqTrans (Batch.Mixed.machineEq _ _ _ _)).eqTrans
    ((originalEq (.refl v) (read k g v t) k (fst g)).eqTrans (updateEq _ _ _ _))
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
  have pastePage := leftField (rightField (rightField data))
  have pivot := leftField (rightField (rightField (rightField data)))
  have args := mapTwo .pairCode key (mapTwo .pairCode marker
    (mapTwo .pairCode pivot (mapTwo .pairCode idx yz)))
  have row := leftField (leftField written)
  have gradeEq := leftField (rightField (rightField (rightField written)))
  exact  .conjIntro (leftField row)
    (.conjIntro ((rightField row).eqTrans (mapThree (Machine.Trip.pasteCode k) pastePage (.refl _) args))
    (.conjIntro (gradeEq.eqTrans (leftField (rightField out))) tape))

def law (k : Nat) (σ : Fin 5 → Term n) :=
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let table := σ 3
  let t := σ 4
  Formula.imp (source k g v table t)
    (.conj (Batch.Mixed.guard k (fst g) v (ticket k g v t))
      (.imp (.eq s (.ternary (Batch.Mixed.machine k) (fst g) v (ticket k g v t)))
        (landedAt k g v s t)))

def proof (k : Nat) : Proof [] (law k Term.var) :=
  .impIntro (.conjIntro (enabledAt (table := .var 3) (.logical (.premise .zero)))
    (.impIntro (arrived (table := .var 3) (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))


end Landing

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
