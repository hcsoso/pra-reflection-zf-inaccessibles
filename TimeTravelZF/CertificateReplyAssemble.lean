import TimeTravelZF.CertificateReplyCell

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

def combineLaw {σ : Pattern.Slots n 16} (ctx : Proof Δ (envOk w g))
    (v : Admissible Δ σ w) (k : Nat) :
    Row Δ w g (arrow (Pattern.form σ pairTag)
      (arrow (cell k (image σ firstArgs)) (arrow (Pattern.form σ grows)
        (arrow (cell k (image σ lastArgs)) (cell k (image σ finalArgs)))))) :=
  (Template.Standard.applyFixed v (fromEnv ctx) (joinProof k)).cast
    (pairMove 3 (.refl _) (pairMove 3 (visible v firstArgs k)
      (pairMove 3 (.refl _) (pairMove 3 (visible v lastArgs k) (visible v finalArgs k)))))

def combine {σ : Pattern.Slots n 16} (ctx : Proof Δ (envOk w g)) (v : Admissible Δ σ w)
    (tag : Row Δ w g (Pattern.form σ pairTag))
    (l : HistoryRow L Δ w g (cell k (image σ firstArgs)))
    (ext : HistoryRow L Δ w g (Pattern.form σ grows))
    (r : HistoryRow L Δ w g (cell k (image σ lastArgs))) :
    HistoryRow L Δ w g (cell k (image σ finalArgs)) :=
  (((((combineLaw ctx v k).history L).apply (tag.history L)).apply l).apply ext).apply r

def encloseLaw {σ : Pattern.Slots n 13} (ctx : Proof Δ (envOk w g))
    (v : Admissible Δ σ w) (k : Nat) :
    Row Δ w g (arrow (Pattern.form σ numberTag)
      (arrow (cell k (image σ innerArgs)) (cell k (image σ outerArgs)))) :=
  (Template.Standard.applyFixed v (fromEnv ctx) (packProof k)).cast
    (pairMove 3 (.refl _) (pairMove 3 (visible v innerArgs k) (visible v outerArgs k)))

def enclose {σ : Pattern.Slots n 13} (ctx : Proof Δ (envOk w g)) (v : Admissible Δ σ w)
    (tag : Row Δ w g (Pattern.form σ numberTag))
    (child : HistoryRow L Δ w g (cell k (image σ innerArgs))) :
    HistoryRow L Δ w g (cell k (image σ outerArgs)) :=
  (((encloseLaw ctx v k).history L).apply (tag.history L)).apply child

end TimeTravelZF.Arithmetic.Certificate.ReplyAssembly
