import TimeTravelZF.CertificateDestinationFinish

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

open Provenance.Restart.Cutoff.Guarded.Dynamic (subL subR)

def fixedPart (k : Nat) := Formula.conj (FamilyCode.ready k)
  (.conj (FamilyCode.grade k) (FamilyCode.physical k))

def retained (i : Fin 29) : Fin 29 :=
  if (10 ≤ i.val ∧ i.val ≤ 16) ∨ i.val = 19 then 0 else i

theorem ignoreReply (k : Nat) :
    (fixedPart k).subst (fun i => Term.var (retained i)) = fixedPart k := by
  unfold fixedPart FamilyCode.ready FamilyCode.grade FamilyCode.physical FamilyCode.fixed Layout.scheme
  simp only [Formula.subst,subL,subR,Provenance.Full.subScheme,Term.subst]
  rfl

def fixedAt (v : ∀ i, Proof Δ (expression w (u i))) :
    Proof Δ (.eq (Pattern.form (direct u) (fixedPart k))
      (Pattern.form (direct (fun i => u (retained i))) (fixedPart k))) := by
  have h := Alignment.specializePlain (directValid v) (fun i => Term.var (retained i)) (fixedPart k)
  rw [ignoreReply] at h
  exact h

def fixedTransfer {u' : Fin 29 → Term n}
    (v : ∀ i, Proof Δ (expression w (u i))) (v' : ∀ i, Proof Δ (expression w (u' i)))
    (same : ∀ i, Proof Δ (.eq (u (retained i)) (u' (retained i)))) :
    Proof Δ (.eq (Pattern.form (direct u) (fixedPart k)) (Pattern.form (direct u') (fixedPart k))) := by
  let l := directValid (xs := fun i => u (retained i)) (fun i => v (retained i))
  let r := directValid (xs := fun i => u' (retained i)) (fun i => v' (retained i))
  exact (fixedAt v).eqTrans ((Alignment.form l.stable r.stable same _).eqTrans (fixedAt v').symmEq)

end Destination
end TimeTravelZF.Arithmetic.Certificate.Template.Bundle