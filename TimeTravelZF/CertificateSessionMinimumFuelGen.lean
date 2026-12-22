import TimeTravelZF.CertificateSessionMinimumFuelBody

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 4000000

namespace Session
variable {D : Session}

open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open History History.Generate History.Generate.Command
open Arithmetic.Certificate.Parameter.Slot (packedCost)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
set_option maxRecDepth 8000
open Inputs Inputs.Archive Inputs.Archive.Links
open Collect.Shared.Reentry
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy (padLabels)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming rows → seedRows
open Travel.Agreement Travel.Agreement.ProofTree.Depth.Ledger
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf
open Launch.BankSeed.Numerals.Batch.Supply renaming snapshot → boardView

open Collect.Shared (Output)

open Arithmetic.Certificate.FamilyCode renaming left → takeL, right → takeR
open CommandProof (pages message)

namespace MinimumBody


namespace Opaque
open Arithmetic.Certificate
open Arithmetic.Certificate.GateCode (Generates)
open Arithmetic.Certificate.MinimumRebuildCode (Produces)
open Scan (cons)
open Pattern (consEval numeralEval)
open Inaccessible.Induction.Transfer
open Legacy (liftTest)
set_option pp.maxSteps 180


open Coding Aux
open Arithmetic.Stopping (two)
open Pattern (eval)
open Slot.MinimumSize

def argCode (u : Term 2) :=
  let f := GateCode.app 1 u (cons (.numeral (program Program.leftCode)) .zero)
  let x := Term.numeral (n := 2) (term (Term.var (n := 2) 0))
  let y := Term.numeral (n := 2) (term (Term.var (n := 2) 1))
  let z := cons (.numeral 1) (cons (.numeral 1) (cons f (cons x .zero)))
  cons x (cons y (cons z .zero))

theorem argCodeEq {u : Term 2} {ρ : Fin 2 → Nat} {f : Program 1} (e : eval ρ u = program f) :
    eval ρ (argCode u) = listCode term (inputs f) := by
  simp only [argCode,GateCode.app,consEval,numeralEval,e]
  rfl

def wrapNext (u : Term 2) :=
  GateCode.app 2 u (cons (.numeral (program (.proj (0 : Fin 3))))
    (cons (.numeral (program (.proj (1 : Fin 3)))) .zero))

theorem wrapNextEq {u : Term 2} {ρ : Fin 2 → Nat} {g : Program 2} (e : eval ρ u = program g) :
    eval ρ (wrapNext u) = program (liftTest g) := by
  simp only [wrapNext,GateCode.app,consEval,numeralEval,e]
  rfl

theorem fuelGen (D : Session) :
    ∃ G : Program 2, ∀ (A : Aux.F) (f : Program 1),
      G.eval (two (formulaCode A) (program f)) = program (source {D with fuel := f} A).next := by
  obtain ⟨u,h⟩ := producesOpen D.k
  let v := Term.unary (n := 2) (Test.term u) (.var 0)
  let w := Term.binary MenuSub.applyList v (argCode (.var 1))
  refine ⟨Test.term (wrapNext (.unary CompileTerm.compiler w)),fun A f => ?_⟩
  let ρ := two (formulaCode A) (program f)
  have hv : eval ρ v = term (opened D.k A) := h A
  have ha : eval ρ (argCode (.var 1)) = listCode term (inputs f) := argCodeEq rfl
  have hw : eval ρ w = term (next {D with fuel := f} A (.var (n := 2) 0) (.var 1)) := by
    rw [show w = Term.binary MenuSub.applyList v (argCode (.var 1)) from rfl,
      TupleCode.binaryEval,hv,ha]
    exact (MenuSub.applyListEq (inputs f) (opened D.k A)).trans
      (congrArg term (plugEq {D with fuel := f} A))
  exact wrapNextEq (CompileTerm.applied ρ hw)

theorem fuelRender (D : Session) (S : Slot 2) (ρ : Fin 2 → Nat) (A : Aux.F) (f : Program 1)
    (width : fuelWidth D.k ≤ S.arity) (fuel : eval ρ (S.code D.fuel) = program f) :
    eval ρ (S.code (source D A).next) = program (source {D with fuel := f} A).next := by
  have lt := Nat.lt_of_succ_le width
  have low := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) lt
  have left := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) lt
  rw [openCost D.k (.roof 0) A] at low
  have gt : 3 < S.arity :=
    Nat.lt_trans (by decide : 3 < 12) (Nat.lt_of_le_of_lt (Nat.le_max_left ..) low)
  have packedEq : eval ρ (S.code (packedCost D.fuel)) = program (packedCost f) :=
    comp (fun e => by cases e.1) fuel (consArgs (symbolEval left) rfl)
  have p : ∀ i, eval ρ (S.code (Test.term (plug D.fuel i))) = program (Test.term (plug f i)) := by
    intro i
    refine Fin.cases rfl (Fin.cases rfl (Fin.cases ?_ (fun j => Fin.elim0 j))) i
    exact comp (fun e => by cases e.1) packedEq (consArgs rfl rfl)
  have h := testSub p (opened D.k A) (Nat.lt_of_le_of_lt (Nat.le_max_right ..) low)
  rw [plugEq D A,show (opened D.k A).subst (plug f) = _ from plugEq {D with fuel := f} A] at h
  exact comp (fun e => by have := e.2; omega) h (consArgs rfl (consArgs rfl rfl))

end Opaque
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
