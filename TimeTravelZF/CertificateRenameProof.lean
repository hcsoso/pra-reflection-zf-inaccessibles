import TimeTravelZF.CertificateRenameAux

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.RenameCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer TreeScan
open TreeScan.Library.Encode (val)

open Aux
open Target (raw l r)
open Substitution (lift liftEq row getX getD memory run scanWith child)
open Substitution (raised raisedSucc)
variable {m d k : Nat} {xs : List (Term n)}

def rename := scanWith step
theorem correct (A : F) (d k : Nat) :
    run step (formulaCode A) d k = formulaCode (A.rename (index d k)) := by
  induction A generalizing d <;>
    simp [formulaCode,nodeEq,output,unpair_pair,F.rename,indexUp, *]

theorem width (A : F) (σ : Nat → Nat) : (A.rename σ).num = A.num := by
  induction A generalizing σ <;> simp only [F.rename,F.num, *]

theorem depth (B : F) (j : Nat) : (Matrix.objects j B).num = B.num := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

theorem stageEq (B : F) (j : Nat) :
    rename.eval (three (formulaCode (Matrix.objects j B)) 0 j) =
      formulaCode (Specialize.stage B j) := by
  have e : index 0 j = (fun i => i+j) := by funext i; simp [index]
  exact (correct _ 0 j).trans (by rw [e]; rfl)

theorem innerEq (B : F) (j : Nat) :
    rename.eval (three (formulaCode (Matrix.objects j B)) 1 (j+1)) =
      formulaCode (Specialize.inside B j) := by
  have e : index 0 (j+1) = (fun i => i+(j+1)) := by funext i; simp [index]
  exact (correct _ 1 (j+1)).trans (by rw [← indexUp 0,e]; rfl)

end TimeTravelZF.Arithmetic.Certificate.RenameCode