import TimeTravelZF.CertificateArchiveCongruence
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
set_option maxHeartbeats 160000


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


def entryMove (k : Nat) (r : Fin 6 → Term n) (u f x c z : Term n) (eq : Proof Δ (.eq a b)) :
    Proof Δ (.eq (entry k r u f x c z a) (entry k r u f x c z b)) := by
  unfold entry
  refine sameDirect (σ := args r u f x c z a a a)
    (τ := args r u f x c z b b b) ?_ (Laws.input k)
  intro j
  have h := eq
  exact Fin.cases (.refl (r 0))
    (Fin.cases (.refl (r 1))
    (Fin.cases (.refl (r 2))
    (Fin.cases (.refl (r 3))
    (Fin.cases (.refl (r 4))
    (Fin.cases (.refl (r 5))
    (Fin.cases (.refl (u))
    (Fin.cases (.refl (f))
    (Fin.cases (.refl (x))
    (Fin.cases (.refl (c))
    (Fin.cases (.refl (z))
    (Fin.cases h
    (Fin.cases h
    (Fin.cases h
    (fun j => Fin.elim0 j)))))))))))))) j

def State.cast (s : State Δ w g k r u f x c z y i a) (e : Proof Δ (.eq a b)) :
    State Δ w g k r u f x c z y i b where
  archive := ⟨s.archive.toValid,s.archive.ctx,s.archive.found.cast (entryMove k r u f x c z (valueMove e))⟩
  denial := reindex s.denial e

def State.trim (s : State Δ w g k r u f x c z y i a) :
    State Δ w g k r u f x c z y (Path.ArithmeticRead.Logic.Machine.Denied.arity a) a :=
  ⟨s.archive,s.denial.trim⟩

end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive