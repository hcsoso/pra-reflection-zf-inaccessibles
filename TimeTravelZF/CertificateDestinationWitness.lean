import TimeTravelZF.CertificateFamilyArguments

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

open Inaccessible.Induction.Answers (pack)
open ClaimCode.Path (fromEnv)

def firstTwenty : List (Term 29) := List.ofFn (fun i : Fin 20 => Term.var (n := 29) ⟨i.val,by omega⟩)
def packed := pack firstTwenty
def witness (u : Fin 29 → Term n) := Pattern.expr u packed

def witnessOk (v : ∀ i, Proof Δ (expression w (u i))) :
    Proof Δ (expression w (witness u)) := Pattern.exprProof _ v packed

def packageSlots (t p c tab : Term n) (u : Fin 29 → Term n) : Fin 5 → Term n :=
  front (witness u) (front t (front p (front c (front tab Fin.elim0))))

def expanded (k : Nat) (t p c tab : Term n) (u : Fin 29 → Term n) (i : Fin 29) :=
  Pattern.expr (packageSlots t p c tab u) (Layout.pattern k i)

def packedRead (i : Fin 29) :=
  (Answers.vector 20 packed).getD i.val .zero

def project (i : Fin 29) (lt : i.val < 20) :
    Proof [] (.eq (.var i) (packedRead i)) := by
  have len : i.val < firstTwenty.length := by simp [firstTwenty,lt]
  have r := NumericBridge.projection (Δ := []) firstTwenty len lt
  have e : firstTwenty.getD i.val .zero = .var i := by
    rw [List.getD,List.getElem?_eq_getElem len,Option.getD_some]
    unfold firstTwenty at len
    exact List.getElem_ofFn len
  rw [e] at r
  exact r

theorem expandFirst (k : Nat) (t p c tab : Term 2) (u : Fin 29 → Term 2)
    (i : Fin 29) (lt : i.val < 20) :
    expanded k t p c tab u i = Pattern.expr u (packedRead i) := by
  let f : Fin 5 → Term 29 := Fin.cases packed (fun _ => .zero)
  have e : (Layout.pattern k i).subst f = packedRead i := by
    rw [Layout.fieldsSub]
    simp only [Layout.fields,Provenance.Full.assignAll,lt,ite_true]
    rfl
  rw [← e,Uniform.Fields.exprSub]
  unfold expanded Layout.pattern Layout.fields Provenance.Full.assignAll
  simp only [lt,ite_true]
  have lift (m : Nat) (x : Term 5) (j : Nat)
      (s r : Fin 5 → Term 2) (h : Pattern.expr s x = Pattern.expr r x) :
      Pattern.expr s ((Answers.vector m x).getD j .zero) =
        Pattern.expr r ((Answers.vector m x).getD j .zero) := by
    induction m generalizing j x with
    | zero => rfl
    | succ m ih =>
      cases j with
      | zero => simp only [Answers.vector,List.getD,List.getElem?_cons_zero,Option.getD_some,
          TreeScan.Travel.fst,Term.unary,Pattern.expr,Pattern.args,Fin.cases_zero,h]
      | succ j =>
        apply ih (TreeScan.Travel.snd x) j
        simp only [TreeScan.Travel.snd,Term.unary,Pattern.expr,Pattern.args,Fin.cases_zero,h]
  exact lift _ _ _ _ _ rfl

end Destination
end TimeTravelZF.Arithmetic.Certificate.Template.Bundle