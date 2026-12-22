import TimeTravelZF.CertificateSessionMinimumLegacyPacked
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
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection

open CommandProof (advances)
open Arithmetic.Certificate
open History.Generate (triple)


namespace Opaque
open Legacy (binary binaryEq packedSuffix)

structure Head where
  gate : Program 1
  check : Program 3
  physical : Program 3
  next : Program 3
  resume : Program 3

structure Tail where
  gate : Program 1
  next : Program 3
  resume : Program 3

def Tail.view (s : Tail) := packedSuffix s.gate s.next s.resume
def zero : Tail := ⟨GateCode.fallback,.zero 3,.zero 3⟩
def prepend (e : Head) (s : Tail) : Tail :=
  ⟨Program.ifOne e.gate (constNat 1 1) s.gate,
    Program.ifOne e.check e.next s.next,Program.ifOne e.physical e.resume s.resume⟩

def hit (e : Head) (a t : Term n) := Formula.eq (.ternary e.check a t .zero) .one
def witness (D : Session) (a table t : Term n) (e : Head) :=
  Formula.conj (.imp (.eq (.unary e.gate (Frozen.callAddress t)) .one) (hit e a t))
    (.conj (.eq (D.minimumWord e.physical a t) (.ternary e.check a t .zero))
      (.imp (D.waitingState a table t) (.imp (modeAt 2 t) (.imp (hit e a t)
        (.imp (evidence D a t e.resume) (advance D a table t (binary e.next)))))))

def selection (v f g : Program 3) (a t : Term n) :
    ArithmeticRow Δ (.eq (.binary (binary (Program.ifOne v f g)) a t)
      (Gates.select (.ternary v a t .zero) (.binary (binary f) a t) (.binary (binary g) a t))) :=
  (binaryEq _ a t).eqTrans (Gates.selection
    (ArithmeticRow.refl (.ternary v a t .zero)) (binaryEq f a t).symmEq (binaryEq g a t).symmEq)

def step (gt : 3 < slot.arity) (D : Session) (a table t : Term n) (e : Head) (s : Tail) :
    Procedure slot Δ (.imp (witness D a table t e) (.imp (claim D a table t s.view)
      (claim D a table t (prepend e s).view))) := by
  let z := Frozen.callAddress t
  let g := packed D.fuel D.k a
  let j := Term.unary .succ (clock t)
  let r := reg D.k D.policy g j
  let x := Travel.pair r (offer r t)
  let b := hit e a t
  let τ := triple j x g
  let υ : Fin 1 → Term n := Fin.cases z Fin.elim0
  let C := (prepend e s).view
  let Γ := (advance D a table t C.next).neg :: evidence D a t C.resume :: modeAt 2 t ::
    D.waitingState a table t :: claim D a table t s.view :: witness D a table t e :: Δ
  have next (Ξ : List (Formula n)) := Gates.choose (slot := slot) gt
    (selection (Δ := Ξ) e.check e.next s.next a t)
  have reply (Ξ : List (Formula n)) := Gates.choose (slot := slot) gt (Gates.selection
    (ArithmeticRow.refl (Δ := Ξ) (.app e.physical τ)) (.refl (.app e.resume τ)) (.refl (.app s.resume τ)))
  have keep (Ξ : List (Formula n)) := Gates.choose (slot := slot) gt (Gates.selection
    (ArithmeticRow.refl (Δ := Ξ) (.app e.gate υ)) (.refl (.app (constNat 1 1) υ)) (.refl (.app s.gate υ)))
  have row (B : Formula n) : Procedure slot (B :: Γ) (witness D a table t e) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_)))))
  refine Service.byCases (A := b) gt (.impIntro ?_) (.impIntro ?_)
  · let Ξ := b :: Γ
    have yes : Procedure slot Ξ b := .logical (.premise .zero)
    have nv := (next Ξ).conjLeft.impElim yes
    have pv := (reply Ξ).conjLeft.impElim (.chainEq gt (row b).conjRight.conjLeft yes)
    have seen := moveObserved (D := D) (a := a) (i := j) gt (.logical (.premise (.succ (.succ .zero)))) pv
    have h := (row b).conjRight.conjRight
    have done := (((h.impElim (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))).impElim
      (.logical (.premise (.succ (.succ (.succ .zero)))))).impElim yes).impElim seen
    have bad : Procedure slot Ξ (advance D a table t C.next).neg := .logical (.premise (.succ .zero))
    have fail := bad.impElim (CommandProof.transport (D := D) (a := a) (table := table) (t := t) gt nv done)
    exact .impElim (.small gt (.impIntro (.absurd (.logical (.premise .zero))))) fail
  · let Ξ := b.neg :: Γ
    have no : Procedure slot Ξ b.neg := .logical (.premise .zero)
    have eq := (keep Ξ).conjRight.impElim (Service.deny gt (row b.neg).conjLeft no)
    let positive := Formula.eq (D.minimumWord e.physical a t) .one
    have prior : Procedure slot (positive :: Ξ) (witness D a table t e) :=
      .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    have pv := (reply Ξ).conjRight.impElim (Service.deny gt (.impIntro
      (.chainEq gt (.symm gt prior.conjRight.conjLeft) (.logical (.premise .zero)))) no)
    have seen := moveObserved (D := D) (a := a) (i := j) gt (.logical (.premise (.succ (.succ .zero)))) pv
    have h : Procedure slot Ξ (claim D a table t s.view) :=
      .logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))
    have tail := ((h.impElim (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))).impElim
      (.logical (.premise (.succ (.succ (.succ .zero)))))).impElim seen
    refine .chainEq gt eq (tail.impElim (.impIntro ?_))
    let Ω := advance D a table t s.view.next :: Ξ
    have nv := (next Ω).conjRight.impElim (.logical (.premise (.succ .zero)))
    have bad : Procedure slot Ω (advance D a table t C.next).neg :=
      .logical (.premise (.succ (.succ .zero)))
    exact bad.impElim (CommandProof.transport (D := D) (a := a) (table := table) (t := t) gt nv (.logical (.premise .zero)))

end Opaque
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
