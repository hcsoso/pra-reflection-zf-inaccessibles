import TimeTravelZF.CertificateDestinationExterior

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

def headerOk (Δ : List (Formula n)) (k : Nat) (v : Fin 4 → Term n) (u : Fin 29 → Term n) :=
  ∀ i : Fin 29, 20 ≤ i.val →
    Proof Δ (.eq (u i) (exterior k (v 1) (v 2) (v 3) (u 28) i))

def raisedHeader {v : Fin 4 → Term n} (h : headerOk Δ k v u) :
    headerOk Δ k (shifted v) (shifted u) := by
  intro i hi
  let xs := front (u 28) (front (u 28) (front (v 1) (front (v 2) (front (v 3) Fin.elim0))))
  let ys := front (up (u 28)) (front (up (u 28)) (front (up (v 1))
    (front (up (v 2)) (front (up (v 3)) Fin.elim0))))
  have step (j : Fin 5) : Proof Δ (.eq (Action.term .shift .zero (xs j)) (ys j)) := by
    have e : ys = shifted xs := by
      funext l
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (fun b => Fin.elim0 b))))) l
    rw [e]
    exact (Action.shiftTerm _ _).symmEq
  have r := Standard.copyExpr .shift .zero xs ys step (Layout.pattern k i)
  exact (mapTwo Shift.expr (h i hi) (.refl _)).eqTrans
    ((Action.shiftTerm _ _).eqTrans r)

def raisedFour {v : Fin 4 → Term n} (h : headerOk Δ k v u) :
    headerOk Δ k (shifted (shifted (shifted (shifted v))))
      (shifted (shifted (shifted (shifted u)))) :=
  raisedHeader (raisedHeader (raisedHeader (raisedHeader h)))

end Destination
end TimeTravelZF.Arithmetic.Certificate.Template.Bundle