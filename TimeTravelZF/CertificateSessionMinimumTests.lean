import TimeTravelZF.CertificateSessionMinimumBody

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
open History History.Generate History.Generate.Command
namespace MinimumBody

def context (t : Term n) := fst (fst (clauses t))
def trees (t : Term n) := fst (snd (clauses t))
def target (t : Term n) := fst (snd (snd (clauses t)))

def virtual (B : Channels) : Program 2 :=
  let L := fun p : Program 2 => Program.leftCode.apply₁ p
  let R := fun p : Program 2 => Program.rightCode.apply₁ p
  let data := R (R (.proj 1))
  (selector B).apply₂ (Program.pairCode.apply₂ (L (L data)) (L (R data))) (L (R (R data)))

def physical (B : Channels) : Program 3 :=
  let L := fun p : Program 3 => Program.leftCode.apply₁ p
  let R := fun p : Program 3 => Program.rightCode.apply₁ p
  let data := R (L (R (R (R (.proj 1)))))
  (selector B).apply₂ (L (R data)) (L data)

def result (B : Channels) (t : Term n) :=
  Term.binary (selector B) (Travel.pair (context t) (trees t)) (target t)

def virtualEq (gt : 3 < slot.arity) (B : Channels) (a t : Term n) :
    Procedure slot Δ (.eq (.binary (virtual B) a t) (result B t)) := by
  let σ : Fin 2 → Term n := Fin.cases a (Fin.cases t Fin.elim0)
  have data := ArithmeticRow.unaryApp (Δ := Δ) .rightCode (.unaryApp .rightCode (.project σ 1))
  have more := ArithmeticRow.unaryApp .rightCode data
  exact .small gt (.binaryApp (selector B) (.binaryApp .pairCode
    (.unaryApp .leftCode (.unaryApp .leftCode data)) (.unaryApp .leftCode more))
    (.unaryApp .leftCode (.unaryApp .rightCode more)))

def physicalEq (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (B : Channels) (i v z t g : Term n) :
    Procedure slot Δ (.eq (.ternary (physical B) i (Travel.pair v (offer z t)) g) (result B t)) := by
  let x := Travel.pair v (offer z t)
  let σ := triple i x g
  have raw := ArithmeticRow.unaryApp (Δ := Δ) .rightCode (.unaryApp .leftCode
    (.unaryApp .rightCode (.unaryApp .rightCode (.unaryApp .rightCode (.project σ 1)))))
  have step : Procedure slot Δ (.eq (snd x) (offer z t)) := .second lt (.small gt (.refl x))
  have body : Procedure slot Δ (.eq (snd (fst (snd (snd (snd x))))) (callData t)) :=
    .second lt (.first lt (.second lt (.second lt step)))
  have keys := ArithmeticRow.unaryApp .leftCode (.unaryApp .rightCode raw)
  have code := ArithmeticRow.unaryApp .leftCode raw
  exact .applyTwo gt (selector B) (.chainEq gt (.small gt keys) (.first lt (.second lt body)))
    (.chainEq gt (.small gt code) (.first lt body))

/-- The two searches can branch on the same row without assuming the body is unique. -/
def synchronized (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (B : Channels) (a i v z t g : Term n) :
    Procedure slot Δ (.conj (.eq (.binary (virtual B) a t)
      (.ternary (physical B) i (Travel.pair v (offer z t)) g))
      (Gates.relates (hit B (context t) (trees t) (target t)) (result B t))) :=
  join gt (.chainEq gt (virtualEq gt B a t) (.symm gt (physicalEq gt lt B i v z t g)))
    (read gt lt B (context t) (trees t) (target t))

end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
