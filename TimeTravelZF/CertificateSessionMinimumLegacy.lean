import TimeTravelZF.CertificateSessionMinimumStep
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

namespace Legacy

def extendBy (u : Program 1) (e : Entry) (s : Suffix) : Suffix :=
  ⟨Program.ifOne u (constNat 1 1) s.gate,
    Program.ifOne (virtual e.body) e.next s.next,
    Program.ifOne (physical e.body) e.resume s.resume⟩

def linked (u : Program 1) (e : Entry) (t : Term n) :=
  Formula.imp (.eq (.unary u (Frozen.callAddress t)) .one) (matchesAt e t)

def witness (D : Session) (a table t : Term n) (u : Program 1) (e : Entry) :=
  Formula.conj (linked u e t) (single D a table t e)

/-- A hit restarts on the selected entry. A miss transports both observed
    outputs to the suffix, where failure forces fallback. -/
def stepVia (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (D : Session) (a table t : Term n) (u : Program 1) (e : Entry) (s : Suffix) (f : Program 2)
    (select : ∀ {Ξ : List (Formula n)}, ArithmeticRow Ξ (.eq (.binary f a t)
      (Gates.select (.binary (virtual e.body) a t) (.binary e.next a t) (.binary s.next a t)))) :
    Procedure slot Δ (.imp (witness D a table t u e) (.imp (claim D a table t s)
      (claim D a table t ({ extendBy u e s with next := f })))) := by
  let z := Frozen.callAddress t
  let p := physical e.body
  let g := packed D.fuel D.k a
  let j := Term.unary .succ (clock t)
  let r := reg D.k D.policy g j
  let x := Travel.pair r (offer r t)
  let b := Formula.eq (result e.body t) .one
  let τ := triple j x g
  let υ : Fin 1 → Term n := Fin.cases z Fin.elim0
  let C := { extendBy u e s with next := f }
  let Γ := (advance D a table t C.next).neg :: evidence D a t C.resume :: modeAt 2 t ::
    D.waitingState a table t :: claim D a table t s :: witness D a table t u e :: Δ
  have next (Ξ : List (Formula n)) := Gates.choose (slot := slot) gt (select (Ξ := Ξ))
  have reply (Ξ : List (Formula n)) := Gates.choose (slot := slot) gt (Gates.selection
    (ArithmeticRow.refl (Δ := Ξ) (.app p τ)) (.refl (.app e.resume τ)) (.refl (.app s.resume τ)))
  have keep (Ξ : List (Formula n)) := Gates.choose (slot := slot) gt (Gates.selection
    (ArithmeticRow.refl (Δ := Ξ) (.app u υ)) (.refl (.app (constNat 1 1) υ)) (.refl (.app s.gate υ)))
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_)))))
  refine Service.byCases (A := b) gt (.impIntro ?_) (.impIntro ?_)
  · let Ξ := b :: Γ
    have yes : Procedure slot Ξ b := (.logical (.premise .zero))
    have matched := (read gt lt e.body (context t) (trees t) (target t)).conjRight.impElim yes
    have nv := (next Ξ).conjLeft.impElim (.chainEq gt (virtualEq gt e.body a t) yes)
    have pv := (reply Ξ).conjLeft.impElim (.chainEq gt (physicalEq gt lt e.body j r r t g) yes)
    have seen := moveObserved (D := D) (a := a) (i := j) gt (.logical (.premise (.succ (.succ .zero)))) pv
    have h : Procedure slot Ξ (witness D a table t u e) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    have done := (((h.conjRight.impElim (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))).impElim (.logical (.premise (.succ (.succ (.succ .zero)))))).impElim matched).impElim seen
    have bad : Procedure slot Ξ (advance D a table t C.next).neg := (.logical (.premise (.succ .zero)))
    have fail := bad.impElim (CommandProof.transport (D := D) (a := a) (table := table) (t := t) gt nv done)
    exact .impElim (.small gt (.impIntro (.absurd (.logical (.premise .zero))))) fail
  · let Ξ := b.neg :: Γ
    have no : Procedure slot Ξ b.neg := (.logical (.premise .zero))
    have miss := Service.deny gt (read gt lt e.body (context t) (trees t) (target t)).conjLeft no
    have h : Procedure slot Ξ (witness D a table t u e) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    have eq := (keep Ξ).conjRight.impElim (Service.deny gt h.conjLeft miss)
    have pv := (reply Ξ).conjRight.impElim (Service.deny gt (.impIntro
      (.chainEq gt (.symm gt (physicalEq gt lt e.body j r r t g)) (.logical (.premise .zero)))) no)
    have seen := moveObserved (D := D) (a := a) (i := j) gt (.logical (.premise (.succ (.succ .zero)))) pv
    have h : Procedure slot Ξ (claim D a table t s) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    have tail := ((h.impElim (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))).impElim (.logical (.premise (.succ (.succ (.succ .zero)))))).impElim seen
    refine .chainEq gt eq (tail.impElim (.impIntro ?_))
    let Ω := advance D a table t s.next :: Ξ
    have nx : Procedure slot Ω b.neg := (.logical (.premise (.succ .zero)))
    have nv := (next Ω).conjRight.impElim (Service.deny gt (.impIntro
      (.chainEq gt (.symm gt (virtualEq gt e.body a t)) (.logical (.premise .zero)))) nx)
    have bad : Procedure slot Ω (advance D a table t C.next).neg := (.logical (.premise (.succ (.succ .zero))))
    exact bad.impElim (CommandProof.transport (D := D) (a := a) (table := table) (t := t) gt nv (.logical (.premise .zero)))

def stepClaim (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (D : Session) (a table t : Term n) (u : Program 1) (e : Entry) (s : Suffix) :
    Procedure slot Δ (.imp (witness D a table t u e) (.imp (claim D a table t s)
      (claim D a table t (extendBy u e s)))) := by
  let σ : Fin 2 → Term n := Fin.cases a (Fin.cases t Fin.elim0)
  exact stepVia gt lt D a table t u e s (Program.ifOne (virtual e.body) e.next s.next)
    (Gates.selection (ArithmeticRow.refl (.app (virtual e.body) σ))
      (.refl (.app e.next σ)) (.refl (.app s.next σ)))

end Legacy
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
