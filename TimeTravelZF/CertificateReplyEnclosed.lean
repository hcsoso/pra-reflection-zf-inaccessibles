import TimeTravelZF.CertificateReplyJoined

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

open Translation (split)
open SourceProgram (value valueOk)
open SourceProgram.Checked (andRow exRow)
open Script.Scan (needLive)
open Bounds (inForm)
variable {r : Fin 6 → Term n} {i b z l u x c y q : Term n}

def witnessEnv (r : Fin 6 → Term n) (l z t a x c : Term n) : Fin 13 → Term n :=
  base (j := 7) r (Fin.cases l (Fin.cases z (Fin.cases t (Fin.cases (value a) (Fin.cases x (Fin.cases c (Fin.cases (value (cons (.numeral 3) a)) (Fin.elim0))))))))

def witnessEnvOk (hr : ∀ j, Proof Δ (expression w (r j)))
    (hl : Proof Δ (expression w l))
    (hz : Proof Δ (expression w z))
    (ht : Proof Δ (expression w t))
    (hx : Proof Δ (expression w x))
    (hc : Proof Δ (expression w c))
    (a : Term n) :
    ∀ j, Proof Δ (expression w (witnessEnv r l z t a x c j)) := by
  unfold witnessEnv
  refine baseOk (j := 7) hr ?_
  intro j
  exact Fin.cases hl (Fin.cases hz (Fin.cases ht (Fin.cases (valueOk _ _) (Fin.cases hx (Fin.cases hc (Fin.cases (valueOk _ _) (fun i => Fin.elim0 i))))))) j


theorem witnessInner (r : Fin 6 → Term n) (l z t a x c : Term n) :
    image (direct (witnessEnv r l z t a x c)) innerArgs =
      fields r l (ClaimCode.Matching.extend z t) (value a) x c :=
  eleven rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem witnessResult (r : Fin 6 → Term n) (l z t a x c : Term n) :
    let s := witnessEnv r l z t a x c
    image (direct s) outerArgs =
      fields r l z (value (cons (.numeral 3) a))
        (Pattern.expr s enclosed.value) (Pattern.expr s enclosed.tree) := by
  dsimp only
  exact eleven rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

def existential (ctx : Proof Δ (envOk w g)) (hr : ∀ j, Proof Δ (expression w (r j)))
    (hl : Proof Δ (expression w l)) (hz : Proof Δ (expression w z))
    (ht : Proof Δ (expression w t)) (hx : Proof Δ (expression w x))
    (hc : Proof Δ (expression w c))
    (ok : Proof Δ (inForm i (cons (.numeral 3) a)))
    (child : HistoryRow L Δ w g (output k r l (ClaimCode.Matching.extend z t) a x c)) :
    let s := witnessEnv r l z t a x c
    HistoryRow L Δ w g (output k r l z (cons (.numeral 3) a)
      (Pattern.expr s enclosed.value) (Pattern.expr s enclosed.tree)) := by
  let v := directValid (witnessEnvOk hr hl hz ht hx hc a)
  have rule := encloseLaw ctx v k
  rw [witnessInner,witnessResult] at rule
  let tag := exRow (fromEnv ctx) (needLive ok)
  exact ((rule.history L).apply (tag.history L)).apply child

end TimeTravelZF.Arithmetic.Certificate.ReplyAssembly
