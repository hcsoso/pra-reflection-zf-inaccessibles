import TimeTravelZF.CertificateDestinationCertify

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

def splitPair {a b : Term n} (ctx : Proof Δ (envOk w g)) (ha : Proof Δ (well w a))
    (hb : Proof Δ (well w b)) (h : HistoryRow L Δ w g (Assembly.conj a b)) :
    HistoryRow L Δ w g a × HistoryRow L Δ w g b := by
  have ok := andOk ha hb
  have c := extendEnv ok ctx
  have p := premise ctx ok
  let l : Row Δ w g (arrow (Assembly.conj a b) a) :=
    ⟨_,introArithmetic ctx ok ha (leftRow c ha p)⟩
  let r : Row Δ w g (arrow (Assembly.conj a b) b) :=
    ⟨_,introArithmetic ctx ok hb (rightRow c hb p)⟩
  exact ⟨(l.history L).apply h,(r.history L).apply h⟩

def parts (v : ∀ i, Proof Δ (expression w (u i))) (ctx : Proof Δ (envOk w g))
    (head : HistoryRow L Δ w g
      (Pattern.form (direct (fun _ : Fin 1 => u 12)) SourceProgram.Checked.Head.property))
    (move : HistoryRow L Δ w g
      (Pattern.form (direct (fun i => u (index i))) (combined k)))
    (out : HistoryRow L Δ w g
      (Pattern.form (direct (fun i : Fin 11 => u (index ⟨i.val,by omega⟩))) (body k))) :
    HistoryRow L Δ w g (Pattern.form (direct u) (FamilyCode.moving k)) ×
    HistoryRow L Δ w g (Pattern.form (direct u) (FamilyCode.checks k)) :=
  splitPair ctx (Pattern.formProof (directValid v).valid _)
    (Pattern.formProof (directValid v).valid _) (certify v (ClaimCode.Path.fromEnv ctx) head move out)

end Destination
end TimeTravelZF.Arithmetic.Certificate.Template.Bundle