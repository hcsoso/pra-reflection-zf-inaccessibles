import TimeTravelZF.CertificateDestinationLaw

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

def certify (v : ∀ i, Proof Δ (expression w (u i))) (G : Ambient Δ w)
    (head : HistoryRow L Δ w (G.tail 0)
      (Pattern.form (direct (fun _ : Fin 1 => u 12)) SourceProgram.Checked.Head.property))
    (move : HistoryRow L Δ w (G.tail 0)
      (Pattern.form (direct (fun i => u (index i))) (combined k)))
    (out : HistoryRow L Δ w (G.tail 0)
      (Pattern.form (direct (fun i : Fin 11 => u (index ⟨i.val,by omega⟩))) (body k))) :
    HistoryRow L Δ w (G.tail 0)
      (Pattern.form (direct u) (.conj (FamilyCode.moving k) (FamilyCode.checks k))) := by
  let env := directValid v
  let rule := (Standard.applyFixed env G (prove k)).history L
  let h := head.cast (Alignment.specializePlain env headAt SourceProgram.Checked.Head.property).symmEq
  let r := move.cast (Alignment.specializePlain env image (combined k)).symmEq
  let o := out.cast (Alignment.specializePlain env output (body k)).symmEq
  exact ((rule.apply h).apply r).apply o

end Destination
end TimeTravelZF.Arithmetic.Certificate.Template.Bundle