import TimeTravelZF.CertificateReplyOutput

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

def pairEnv (r : Fin 6 → Term n) (l u z a b x c y q : Term n) : Fin 16 → Term n :=
  base (j := 10) r (Fin.cases l (Fin.cases u (Fin.cases z (Fin.cases (value a) (Fin.cases (value b) (Fin.cases x (Fin.cases c (Fin.cases y (Fin.cases q (Fin.cases (value (split (.numeral 2) a b)) (Fin.elim0)))))))))))

def pairEnvOk (hr : ∀ j, Proof Δ (expression w (r j)))
    (hl : Proof Δ (expression w l))
    (hu : Proof Δ (expression w u))
    (hz : Proof Δ (expression w z))
    (hx : Proof Δ (expression w x))
    (hc : Proof Δ (expression w c))
    (hy : Proof Δ (expression w y))
    (hq : Proof Δ (expression w q))
    (a : Term n) (b : Term n) :
    ∀ j, Proof Δ (expression w (pairEnv r l u z a b x c y q j)) := by
  unfold pairEnv
  refine baseOk (j := 10) hr ?_
  intro j
  exact Fin.cases hl (Fin.cases hu (Fin.cases hz (Fin.cases (valueOk _ _) (Fin.cases (valueOk _ _) (Fin.cases hx (Fin.cases hc (Fin.cases hy (Fin.cases hq (Fin.cases (valueOk _ _) (fun i => Fin.elim0 i)))))))))) j



theorem joinLeft (r : Fin 6 → Term n) (l u z a b x c y q : Term n) :
    image (direct (pairEnv r l u z a b x c y q)) firstArgs =
      fields r l z (value a) x c :=
  eleven rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem joinRight (r : Fin 6 → Term n) (l u z a b x c y q : Term n) :
    image (direct (pairEnv r l u z a b x c y q)) lastArgs =
      fields r u z (value b) y q :=
  eleven rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem joinResult (r : Fin 6 → Term n) (l u z a b x c y q : Term n) :
    let s := pairEnv r l u z a b x c y q
    image (direct s) finalArgs =
      fields r u z (value (split (.numeral 2) a b))
        (Pattern.expr s joined.value) (Pattern.expr s joined.tree) := by
  dsimp only
  exact eleven rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end TimeTravelZF.Arithmetic.Certificate.ReplyAssembly
