import TimeTravelZF.CertificateReplySavedCell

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

def output (k : Nat) (r : Fin 6 → Term n) (l z a x c : Term n) :=
  cell k (fields r l z (value a) x c)

theorem eleven {α : Sort _} {x y : Fin 11 → α}
    (h0 : x 0 = y 0)
    (h1 : x 1 = y 1)
    (h2 : x 2 = y 2)
    (h3 : x 3 = y 3)
    (h4 : x 4 = y 4)
    (h5 : x 5 = y 5)
    (h6 : x 6 = y 6)
    (h7 : x 7 = y 7)
    (h8 : x 8 = y 8)
    (h9 : x 9 = y 9)
    (h10 : x 10 = y 10) : x = y := by
  funext j
  exact Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3 (Fin.cases h4 (Fin.cases h5 (Fin.cases h6 (Fin.cases h7 (Fin.cases h8 (Fin.cases h9 (Fin.cases h10 (fun i => Fin.elim0 i))))))))))) j

def base (r : Fin 6 → Term n) (xs : Fin j → Term n) (i : Fin (6+j)) :=
  if h : i.val < 6 then r ⟨i.val,h⟩ else xs ⟨i.val-6,by omega⟩

def baseOk {xs : Fin j → Term n} (hr : ∀ i, Proof Δ (expression w (r i)))
    (h : ∀ i, Proof Δ (expression w (xs i))) :
    ∀ i, Proof Δ (expression w (base r xs i)) := by
  intro i
  unfold base
  split
  · exact hr _
  · exact h _

def grow (l u : Term n) :=
  Pattern.form (direct (Scan.slots l u)) (Inaccessible.Induction.NumericBridge.Tower.Runtime.extendsLog
    (.var 0) (.var 1))

theorem growsAt (xs : Fin 16 → Term n) :
    Pattern.form (direct xs) grows = grow (xs 6) (xs 7) := by
  rfl

end TimeTravelZF.Arithmetic.Certificate.ReplyAssembly
