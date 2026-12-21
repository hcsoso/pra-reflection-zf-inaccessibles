import TimeTravelZF.CertificateBundleServe

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ReplyAssembly
open PRLogic PRA
variable {Ξ₀ : List (Formula 2)}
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

open Inaccessible.Induction.NumericBridge.Tower.Runtime (extendsLog identity chain subExtension)
variable {f : Fin j → Term n}

def growVar (ok : ∀ i, Proof Δ (expression w (f i))) (b e : Fin j) :
    Proof Δ (.eq (Pattern.form (direct f) (extendsLog (.var b) (.var e))) (grow (f b) (f e))) := by
  let r : Fin 2 → Term j := Scan.slots (.var b) (.var e)
  have h := specializePlain (directValid ok) r (extendsLog (.var (n := 2) 0) (.var 1))
  rw [subExtension] at h
  have q : (fun i => Pattern.expr (direct f 0) (r i)) = Scan.slots (f b) (f e) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i
  rw [q] at h
  exact h

def growRefl (ctx : Proof Δ (envOk w g)) (ht : Proof Δ (expression w t)) :
    Row Δ w g (grow t t) := by
  have ok : ∀ j : Fin 1, Proof Δ (expression w ((fun _ => t) j)) := fun _ => ht
  exact (Template.Standard.applyFixed (directValid (xs := fun _ : Fin 1 => t) ok)
    (fromEnv ctx) (identity (.var 0))).cast (growVar (f := fun _ : Fin 1 => t) ok 0 0)

def growTrans (ctx : Proof Δ (envOk w g)) (ht : Proof Δ (expression w t))
    (ha : Proof Δ (expression w a)) (he : Proof Δ (expression w e))
    (left : HistoryRow L Δ w g (grow t a)) (right : HistoryRow L Δ w g (grow a e)) :
    HistoryRow L Δ w g (grow t e) := by
  let u : Fin 3 → Term n := Fin.cases t (Fin.cases a (fun _ => e))
  have ok : ∀ j, Proof Δ (expression w (u j)) := fun j =>
    Fin.cases ht (Fin.cases ha (fun _ => he)) j
  have law : Proof [] (Formula.imp (extendsLog (.var (n := 3) 0) (.var 1))
      (.imp (extendsLog (.var 1) (.var 2)) (extendsLog (.var 0) (.var 2)))) :=
    .impIntro (.impIntro (chain (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
  let r := (Template.Standard.applyFixed (directValid ok) (fromEnv ctx) law).cast
    (pairMove 3 (growVar ok 0 1) (pairMove 3 (growVar ok 1 2) (growVar ok 0 2)))
  exact ((r.history L).apply left).apply right


end TimeTravelZF.Arithmetic.Certificate.ReplyAssembly
