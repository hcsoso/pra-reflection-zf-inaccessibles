import TimeTravelZF.CertificateDestinationStatic

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Bundle
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Parameter (Slot)
open Pattern (Slots extend)
open Standard (Admissible Stable)
open ClaimCode.Path.ArithmeticRead (direct directValid)
variable {n m j : Nat} {Δ : List (Formula n)} {w g : Term n}
variable {σ τ : Slots n m} {xs ys : Fin m → Term n}
set_option maxHeartbeats 1800000

open Walk (Action)
open Maximal (existsCode)
open Alignment (EqualAt)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up freshOk)
open Recover (fresh)
variable {r : Action n} {c : Nat} {t a : Term n} {L : HistoryInduction.Language}


namespace Destination
open Inaccessible.Induction
open ClaimCode.Operand.Closure.Archive.Descent.Redirect (combined)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply.Physical (body bodyAt)
open SourceProgram.Checked (Head.property)
variable {k : Nat} {u : Fin 29 → Term n}

open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open Pattern (expr)

def exterior (k : Nat) (p c₀ tab t : Term n) (i : Fin 29) :=
  expr (front t (front t (front p (front c₀ (front tab Fin.elim0))))) (Layout.pattern k i)

theorem exteriorAt (k : Nat) (p c₀ tab t : Term n) (u : Fin 29 → Term n)
    (i : Fin 29) (h : 20 ≤ i.val) :
    exterior k p c₀ tab t i = expanded k t p c₀ tab u i := by
  have substExpr {m j : Nat} (σ : Fin m → Term n) (τ : Fin j → Term m) (t : Term j) :
      expr σ (t.subst τ) = expr (fun i => expr σ (τ i)) t := by
    induction t with
    | var => rfl
    | app f xs ih => simp only [Term.subst,Pattern.expr,ih]
  by_cases mid : 21 ≤ i.val ∧ i.val < 27
  · unfold exterior expanded
    rw [Uniform.Fields.patternHead k i mid]
    rw [substExpr,substExpr]
    apply congrArg (fun σ => expr σ (Uniform.Fields.headPattern k i))
    funext j
    exact Fin.cases rfl (Fin.cases rfl (fun l => Fin.elim0 l)) j
  · have e : i = 20 ∨ i = 27 ∨ i = 28 := by omega
    rcases e with rfl|rfl|rfl <;> rfl

end Destination
end TimeTravelZF.Arithmetic.Certificate.Template.Bundle