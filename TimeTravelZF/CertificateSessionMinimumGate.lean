import TimeTravelZF.CertificateSessionMinimumSite
import TimeTravelZF.CertificateSessionMinimumRouteLaw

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
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming code → permitCode

open Travel.Agreement.ProofTree.Depth.Ledger renaming funded → fundedProgram
open Arithmetic.Certificate

def chain : List Entry → Program 1
  | [] => GateCode.fallback
  | e :: L => Program.ifOne (gate e.body) (constNat 1 1) (chain L)

def rawGate (k : Nat) (L : List Entry) :=
  Program.ifOne (fundedProgram (permitCode k)) (constNat 1 1) (fundedProgram (chain L))

def missChain (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (t : Term n) (L : List Entry) (no : Procedure slot Δ (available t L).neg) :
    let z := Frozen.callAddress t
    Procedure slot Δ (.eq (.unary (chain L) z) (.unary GateCode.fallback z)) := by
  match L with
  | [] => exact .small gt (.refl _)
  | e :: L =>
    let z := Frozen.callAddress t
    let σ : Fin 1 → Term n := Fin.cases z Fin.elim0
    have miss : Procedure slot Δ (matchesAt e t).neg :=
      .impElim (.small gt (.impIntro (.impIntro (.impElim (.logical (.premise (.succ .zero)))
        (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (.logical (.premise (.succ .zero)))))))))) no
    have tail : Procedure slot Δ (available t L).neg :=
      .impElim (.small gt (.impIntro (.impIntro (.impElim (.logical (.premise (.succ .zero)))
        (.impIntro (.logical (.premise (.succ .zero)))))))) no
    have eq := Gates.choose (slot := slot) gt (Gates.selection (Δ := Δ)
      (.refl (.app (gate e.body) σ)) (.refl (.app (constNat 1 1) σ)) (.refl (.app (chain L) σ)))
    exact .chainEq gt (eq.conjRight.impElim (Service.deny gt (atCall gt lt e t) miss))
      (missChain gt lt t L tail)

variable {p q : Program 1} {z : Term n}

def paidCongr (gt : 3 < slot.arity) (a b : Program 1)
    (e : Procedure slot Δ (.eq (.unary p z) (.unary q z))) :
    Procedure slot Δ (.eq (.unary (Internal.gate a b p) z) (.unary (Internal.gate a b q) z)) := by
  let σ : Fin 1 → Term n := Fin.cases z Fin.elim0
  let x := Term.app (Program.sub.apply₂ a b) σ
  let y := Term.app (Program.sub.apply₂ b a) σ
  let w := Term.app (.zero 1) σ
  have eq (r : Program 1) : ArithmeticRow Δ (.eq (.unary (Internal.gate a b r) z)
      (.ternary .ifZero x (.ternary .ifZero y (.unary r z) w) w)) :=
    .ternaryApp (σ := σ) .ifZero (.refl x)
      (.ternaryApp .ifZero (.refl y) (.refl (.app r σ)) (.refl w)) (.refl w)
  exact .chainEq gt (.small gt (eq p)) (.chainEq gt
    (.mapThree gt .ifZero (.small gt (.refl x))
      (.mapThree gt .ifZero (.small gt (.refl y)) e (.small gt (.refl w))) (.small gt (.refl w)))
    (.small gt (eq q).symmEq))

def rawMiss (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (k : Nat) (t : Term n) (L : List Entry) (no : Procedure slot Δ (available t L).neg) :
    let z := Frozen.callAddress t
    Procedure slot Δ (.eq (.unary (rawGate k L) z) (.unary (legacyGate Mode.baseline k) z)) := by
  let z := Frozen.callAddress t
  let σ : Fin 1 → Term n := Fin.cases z Fin.elim0
  let x := Term.app (fundedProgram (permitCode k)) σ
  let y := Term.app (constNat 1 1) σ
  let c := fundedProgram (chain L)
  let d := fundedProgram GateCode.fallback
  have e : Procedure slot Δ (.eq (.unary c z) (.unary d z)) :=
    paidCongr gt _ _ (missChain gt lt t L no)
  have eq (r : Program 1) := Gates.selection (Δ := Δ) (.refl x) (.refl y) (.refl (.app r σ))
  exact .chainEq gt (.small gt (eq c)) (.chainEq gt
    (.mapThree gt .ifZero (.small gt (.refl _))
      (.mapThree gt .ifZero (.small gt (.refl _)) e (.small gt (.refl _))) e)
    (.small gt (eq d).symmEq))

def fallbackProof (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (t : Term n) (L : List Entry) (testEq : D.test = Mode.Screen.ordinary D.k (rawGate D.k L)) :
    Procedure slot Δ (fallbackAt D t L) := by
  let z := Frozen.callAddress t
  let σ : Fin 1 → Term n := Fin.cases z Fin.elim0
  let p := rawGate D.k L
  let q := legacyGate Mode.baseline D.k
  let A := Formula.eq (.unary catalogTest z) .one
  have eq (Γ : List (Formula n)) := Gates.choose (slot := slot) gt (Gates.selection (Δ := Γ)
    (.refl (.app catalogTest σ)) (.refl (.app p σ)) (.refl (.app q σ)))
  unfold fallbackAt
  rw [testEq]
  refine .impIntro (Service.byCases (A := A) gt (.impIntro ?_) (.impIntro ?_))
  · exact .chainEq gt ((eq _).conjLeft.impElim (.logical (.premise .zero)))
      (rawMiss gt lt D.k t L (.logical (.premise (.succ .zero))))
  · exact (eq _).conjRight.impElim (.logical (.premise .zero))

end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
