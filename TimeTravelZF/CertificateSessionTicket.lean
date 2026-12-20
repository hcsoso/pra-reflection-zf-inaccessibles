import TimeTravelZF.CertificateSessionCommandState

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


def expandTrip (k : Nat) (v x y s r : Term n) :
    Proof Δ (.eq (.binary (Command.expandCode k) v (askTrip x y s r .one))
      (issueTravel k (Generate.decode v).log (Generate.decode v).board
        (Sequence.Journey.addr x y s r) .one)) := by
  let z := askTrip x y s r .one
  let σ := triple z v (Term.zero (n := n))
  have eq : Proof Δ (.eq (.ternary (Command.compile k (.proj 0)) z v .zero)
      (.binary (Command.expandCode k) v z)) :=
    binaryComp _ (.proj 1) (.proj 0) σ (.equation (.proj 1 σ)) (.equation (.proj 0 σ))
  exact eq.symmEq.eqTrans (emitTrip (driver := .proj 0) (i := z) (g := .zero)
    k (.equation (.proj 0 σ)))

def ticket (k : Nat) (g v t : Term n) :=
  Term.ternary (liftCommand k (Nested.Shelf.Carrier.issue true k))
    (clock t) (Travel.pair v (Session.call t)) g

def read (k : Nat) (g v t : Term n) :
    let a := Nested.Shelf.note (callKey t)
    Proof Δ (.eq (ticket k g v t) (Batch.Mixed.original
      (issueTravel k (Generate.decode v).log (Generate.decode v).board
        (Sequence.Journey.addr (keyDot a) (markDot a) (markDot a) (Travel.Inputs.Annotation.origin a)) .one))) := by
  let ctx := fst (fst (clauses t))
  let cs := fst (snd (clauses t))
  let f := fst (snd (snd (clauses t)))
  let log := fst (papers t)
  let shelf := snd (snd (localData t))
  let a := Nested.Shelf.note (callKey t)
  have ask : Proof Δ (.eq (.ternary (Nested.Shelf.Carrier.issue true k) (clock t)
      (Travel.pair v (Session.call t)) g)
      (askTrip (keyDot a) (markDot a) (markDot a) (Travel.Inputs.Annotation.origin a) .one)) :=
    (Nested.Shelf.Carrier.issueEq true k (clock t) v g ctx cs f log shelf).eqTrans
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode (Nested.Shelf.Carrier.valueEq true) (.refl _)))
  have out := (mapTwo (Command.expandCode k) (.refl v) ask).eqTrans
    (expandTrip k v (keyDot a) (markDot a) (markDot a) (Travel.Inputs.Annotation.origin a))
  exact (liftEq k _ (clock t) v (Session.call t) g).eqTrans
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) out))

def rowsAt (k : Nat) (g v table t : Term n) :=
  let dst := Generate.decode v
  let log := fst (papers t)
  Nested.Shelf.valid k (History.header g).budget table dst.log dst.board log
    (Travel.size log) (fst (snd (localData t))) (fst (fst (clauses t)))
    (snd (fst (clauses t))) (fst (snd (clauses t)))

def negative (t : Term n) :=
  Travel.mem (fst (fst (clauses t))) (Exit.neg (fst (snd (snd (clauses t)))))

def source (k : Nat) (g v table t : Term n) :=
  Formula.conj (rowsAt k g v table t)
    (.conj (negative t) (Internal.lower (Generate.decode v).grade .one))

def enabledAt (old : Proof Δ (source k g v table t)) :
    Proof Δ (Batch.Mixed.guard k (fst g) v (ticket k g v t)) := by
  let z := callKey t
  let dst := Generate.decode v
  have entry := Nested.Shelf.select (Proof.conjLeft old) (Proof.conjLeft (Proof.conjRight old))
  have detail := Nested.denial (Proof.conjLeft entry)
  have page := Proof.conjRight (Proof.conjRight (Proof.conjRight detail))
  have credit : Proof Δ (Internal.lower (amountAt z) (.unary .succ .one)) :=
    extendBound (Nested.surplus (.conjLeft entry)) (incBound (incBound (fitOfGap (zeroAdd _))))
  have link := ChoiceBatch.unpack (Proof.conjLeft (Proof.conjRight page))
  have pos := positiveOf (extendBound credit (incBound (fitOfGap (zeroAdd .one))))
  have guard := link.guards pos
  have enough := replaceBound (Reserve.amount (levelAt z) (Nested.Shelf.first z)
    (amountAt z) (historyA z)).symmEq (.refl _) credit
  have eq := travelEq (L := .one) (H := .one) (t := Sequence.Journey.addr (keyDot (Nested.Shelf.note z)) (markDot (Nested.Shelf.note z)) (markDot (Nested.Shelf.note z)) (Travel.Inputs.Annotation.origin (Nested.Shelf.note z))) (.refl _) (.refl _) guard
  exact originalOK (.refl v) (read k g v t)
    (travelOK (src := dst) (cfg := History.header g) eq guard enough (.conjRight (.conjRight old)))

end Landing

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
