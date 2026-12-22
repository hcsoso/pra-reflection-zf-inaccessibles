import TimeTravelZF.CertificateSessionMinimumArm
import TimeTravelZF.CertificateSessionMinimumFold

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

/-- A suffix is represented by its three programs. -/
structure Suffix where
  gate : Program 1
  next : Program 2
  resume : Program 3

def empty : Suffix := ⟨GateCode.fallback, .zero 2, .zero 3⟩

def extend (e : Entry) (s : Suffix) : Suffix :=
  ⟨Program.ifOne (gate e.body) (constNat 1 1) s.gate,
    Program.ifOne (virtual e.body) e.next s.next,
    Program.ifOne (physical e.body) e.resume s.resume⟩

def evidence (D : Session) (a t : Term n) (p : Program 3) :=
  D.minimumObserved a (.unary .succ (clock t)) (D.minimumWord p a t)

def advance (D : Session) (a table t : Term n) (p : Program 2) :=
  advances D a table t (.binary p a t)

def single (D : Session) (a table t : Term n) (e : Entry) :=
  Formula.imp (D.waitingState a table t) (.imp (modeAt 2 t) (.imp (matchesAt e t)
    (.imp (evidence D a t e.resume) (advance D a table t e.next))))

def claim (D : Session) (a table t : Term n) (s : Suffix) :=
  let z := Frozen.callAddress t
  Formula.imp (D.waitingState a table t) (.imp (modeAt 2 t) (.imp (evidence D a t s.resume)
    (.imp (advance D a table t s.next).neg (.eq (.unary s.gate z) (.unary GateCode.fallback z)))))

def nilClaim (gt : 3 < slot.arity) (D : Session) (a table t : Term n) :
    Procedure slot Δ (claim D a table t empty) :=
  .impIntro (.impIntro (.impIntro (.impIntro (.small gt (.refl _)))))

def singleOfRestart {e : Entry} (body : RestartAt slot D a table t e) :
    Procedure slot Δ (single D a table t e) :=
  .impIntro (.impIntro (.impIntro (.impIntro
    (body (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))

/-- A hit restarts on the selected entry. A miss transports both observed
    outputs to the suffix, where failure forces fallback. -/
def stepClaim (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (D : Session) (a table t : Term n) (e : Entry) (s : Suffix) :
    Procedure slot Δ (.imp (single D a table t e) (.imp (claim D a table t s)
      (claim D a table t (extend e s)))) := by
  let z := Frozen.callAddress t
  let v := virtual e.body
  let p := physical e.body
  let g := packed D.fuel D.k a
  let j := Term.unary .succ (clock t)
  let r := reg D.k D.policy g j
  let x := Travel.pair r (offer r t)
  let b := Formula.eq (result e.body t) .one
  let σ : Fin 2 → Term n := Fin.cases a (Fin.cases t Fin.elim0)
  let τ := triple j x g
  let υ : Fin 1 → Term n := Fin.cases z Fin.elim0
  let C := extend e s
  let Γ := (advance D a table t C.next).neg :: evidence D a t C.resume :: modeAt 2 t ::
    D.waitingState a table t :: claim D a table t s :: single D a table t e :: Δ
  have next (Ξ : List (Formula n)) := Gates.choose (slot := slot) gt (Gates.selection
    (ArithmeticRow.refl (Δ := Ξ) (.app v σ)) (.refl (.app e.next σ)) (.refl (.app s.next σ)))
  have reply (Ξ : List (Formula n)) := Gates.choose (slot := slot) gt (Gates.selection
    (ArithmeticRow.refl (Δ := Ξ) (.app p τ)) (.refl (.app e.resume τ)) (.refl (.app s.resume τ)))
  have keep (Ξ : List (Formula n)) := Gates.choose (slot := slot) gt (Gates.selection
    (ArithmeticRow.refl (Δ := Ξ) (.app (gate e.body) υ)) (.refl (.app (constNat 1 1) υ)) (.refl (.app s.gate υ)))
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_)))))
  refine Service.byCases (A := b) gt (.impIntro ?_) (.impIntro ?_)
  · let Ξ := b :: Γ
    have yes : Procedure slot Ξ b := (.logical (.premise .zero))
    have matched := (read gt lt e.body (context t) (trees t) (target t)).conjRight.impElim yes
    have nv := (next Ξ).conjLeft.impElim (.chainEq gt (virtualEq gt e.body a t) yes)
    have pv := (reply Ξ).conjLeft.impElim (.chainEq gt (physicalEq gt lt e.body j r r t g) yes)
    have seen := moveObserved (D := D) (a := a) (i := j) gt (.logical (.premise (.succ (.succ .zero)))) pv
    have h : Procedure slot Ξ (single D a table t e) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    have done := (((h.impElim (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))).impElim (.logical (.premise (.succ (.succ (.succ .zero)))))).impElim matched).impElim seen
    have bad : Procedure slot Ξ (advance D a table t C.next).neg := (.logical (.premise (.succ .zero)))
    have fail := bad.impElim (CommandProof.transport (D := D) (a := a) (table := table) (t := t) gt nv done)
    exact .impElim (.small gt (.impIntro (.absurd (.logical (.premise .zero))))) fail
  · let Ξ := b.neg :: Γ
    have no : Procedure slot Ξ b.neg := (.logical (.premise .zero))
    have miss := Service.deny gt (read gt lt e.body (context t) (trees t) (target t)).conjLeft no
    have eq := (keep Ξ).conjRight.impElim (Service.deny gt (atCall gt lt e t) miss)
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

end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
