import TimeTravelZF.CertificateReplyPackLaw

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

def cell (k : Nat) (xs : Fin 11 → Term n) := Pattern.form (direct xs) (body k)

def image (σ : Pattern.Slots n j) (f : Fin 11 → Term j) :=
  fun i => Pattern.expr (σ 0) (f i)

def visible (v : Admissible Δ σ w) (f : Fin 11 → Term j) (k : Nat) :
    Proof Δ (.eq (Pattern.form σ ((body k).subst f)) (cell k (image σ f))) :=
  specializePlain v f (body k)

def cellOk (v : Admissible Δ σ w) (f : Fin 11 → Term j) (k : Nat) :
    Proof Δ (well w (cell k (image σ f))) :=
  Pattern.formProof (directValid ((v.plug f).valid 0)).valid (body k)

def atom {σ : Pattern.Slots n 10} (v : Admissible Δ σ w) (i : Nat)
    (h : Row Δ w g (Pattern.form (n := n) (m := 10) σ (result k i))) :
    Row Δ w g (cell k (image σ (leafSlots i))) := by
  rw [leafBody] at h
  exact h.cast (visible v _ _)

end TimeTravelZF.Arithmetic.Certificate.ReplyAssembly
