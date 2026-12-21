import TimeTravelZF.CertificateReplyPairArgs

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

def conjunction (ctx : Proof Δ (envOk w g)) (hr : ∀ j, Proof Δ (expression w (r j)))
    (hl : Proof Δ (expression w l)) (hu : Proof Δ (expression w u))
    (hz : Proof Δ (expression w z)) (hx : Proof Δ (expression w x))
    (hc : Proof Δ (expression w c)) (hy : Proof Δ (expression w y))
    (hq : Proof Δ (expression w q))
    (ok : Proof Δ (inForm i (split (.numeral 2) a b)))
    (left : HistoryRow L Δ w g (output k r l z a x c))
    (ext : HistoryRow L Δ w g (grow l u))
    (right : HistoryRow L Δ w g (output k r u z b y q)) :
    let s := pairEnv r l u z a b x c y q
    HistoryRow L Δ w g (output k r u z (split (.numeral 2) a b)
      (Pattern.expr s joined.value) (Pattern.expr s joined.tree)) := by
  let v := directValid (pairEnvOk hr hl hu hz hx hc hy hq a b)
  have rule := combineLaw ctx v k
  rw [joinLeft,joinRight,joinResult,growsAt] at rule
  let tag := andRow (fromEnv ctx) (needLive ok)
  exact ((((rule.history L).apply (tag.history L)).apply left).apply ext).apply right

end TimeTravelZF.Arithmetic.Certificate.ReplyAssembly
