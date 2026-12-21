import TimeTravelZF.CertificateReplyRetag

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ReplyAssembly
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (freshOk up)
open Recover (fresh)
variable {n : Nat} {Δ : List (Formula n)} {w g m h p a e t : Term n}
set_option maxHeartbeats 1600000

open Template.Alignment (specializePlain)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply.Physical
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Template.Standard (Admissible)
open SourceProgram.Checked (normalized pairValue)
variable {k j : Nat} {σ : Pattern.Slots n j} {L : HistoryInduction.Language}

def withSource (xs : Fin 11 → Term n) (t : Term n) (j : Fin 12) :=
  if h : j.val < 11 then xs ⟨j.val,h⟩ else t

theorem original (xs : Fin 11 → Term n) (t : Term n) :
    image (direct (withSource xs t)) origin = xs := by
  funext j
  change withSource xs t j.castSucc = _
  unfold withSource
  rw [dite_eq_left (show j.castSucc.val < 11 from j.isLt)]
  rfl

def retag {xs : Fin 11 → Term n} (ctx : Proof Δ (envOk w g))
    (args : ∀ i, Proof Δ (expression w (xs i))) (ht : Proof Δ (expression w t))
    (eq : Row Δ w g (equals t (xs 8))) (old : Row Δ w g (cell k xs)) :
    Row Δ w g (cell k (image (direct (withSource xs t)) corrected)) := by
  have ok : ∀ i, Proof Δ (expression w (withSource xs t i)) := by
    intro i
    unfold withSource
    split
    · exact args _
    · exact ht
  let v := directValid ok
  have e := visible v origin k
  rw [original] at e
  have r := (Template.Standard.applyFixed v (fromEnv ctx) (retagProof k)).cast
    (pairMove 3 (.refl (equals t (xs 8))) (pairMove 3 e (visible v corrected k)))
  have out := cellOk v corrected k
  have mid := arrowOk (Pattern.formProof (directValid args).valid (body k)) out
  exact ⟨_,applyRow ctx out (applyRow ctx mid r.check eq.check) old.check⟩

end TimeTravelZF.Arithmetic.Certificate.ReplyAssembly
