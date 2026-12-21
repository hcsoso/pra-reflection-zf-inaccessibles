import TimeTravelZF.CertificateArchiveDispatch
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan
open TreeScan.Travel.Agreement.ProofTree.Depth
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open Inputs.Archive Inputs.Archive.Links
open Inputs ProofTree
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Ledger
open Inaccessible.Induction
open NumericBridge.Tower (Site)
variable {n : Nat} {Δ : List (Formula n)} {G : Site n} {u f x c z a b t : Term n}
set_option maxHeartbeats 1800000


open Template (Row)
open Path.ArithmeticRead (direct directValid)
open Path (unary fromEnv)
open SourceProgram (value valueOk)
variable {w g : Term n}

namespace Descent
variable {k : Nat} {r : Fin 6 → Term n}

open Path.ArithmeticRead.Logic.Machine (truthValid truthAnd)
open Path.ArithmeticRead.Logic.Machine.Denied (Challenge pairLaw)
open Template (HistoryRow pairMove)
open Translation (split)
open Bounds (inForm)
open Matching (linksAt numbers)
variable {i y : Term n} {L : HistoryInduction.Language}


open Pattern (Slots extend)
variable {m : Nat}

def sameExpr (σ τ : Fin m → Term n)
    (eq : ∀ i, Proof Δ (.eq (σ i) (τ i))) (t : Term m) :
    Proof Δ (.eq (Pattern.expr σ t) (Pattern.expr τ t)) := by
  match t with
  | .var i => exact eq i
  | .app f xs =>
    exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (Parameter.Slot.argsEq (xs := fun i => Pattern.expr σ (xs i)) (ys := fun i => Pattern.expr τ (xs i))
        (fun i => sameExpr σ τ eq (xs i)))))

def sameExtend {σ τ : Slots n m}
    (eq : ∀ d i, Proof Δ (.eq (σ d i) (τ d i))) (d : Nat) (i : Fin (m+1)) :
    Proof Δ (.eq (extend σ d i) (extend τ d i)) := by
  cases i using Fin.cases with
  | zero => exact .refl _
  | succ i => exact eq (d+1) i

def sameForm {m : Nat} (σ τ : Slots n m)
    (eq : ∀ d i, Proof Δ (.eq (σ d i) (τ d i))) (A : Formula m) :
    Proof Δ (.eq (Pattern.form σ A) (Pattern.form τ A)) := by
  match A with
  | .falsum => exact .refl _
  | .eq x y => exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode
      (sameExpr _ _ (eq 0) x) (sameExpr _ _ (eq 0) y))
  | .imp a b => exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode
      (sameForm σ τ eq a) (sameForm σ τ eq b))
  | .conj a b => exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode
      (sameForm σ τ eq a) (sameForm σ τ eq b))
  | .all a => exact mapTwo .nodeCode (.refl _) (sameForm _ _ (sameExtend eq) a)
  | .ex a => exact mapTwo .nodeCode (.refl _) (sameForm _ _ (sameExtend eq) a)


def sameDirect {σ τ : Fin m → Term n} (eq : ∀ i, Proof Δ (.eq (σ i) (τ i))) (A : Formula m) :
    Proof Δ (.eq (Pattern.form (direct σ) A) (Pattern.form (direct τ) A)) := by
  apply sameForm
  intro d i
  cases d with
  | zero => exact eq i
  | succ d => exact mapTwo Substitution.raise (.refl _) (eq i)

end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive