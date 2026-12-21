import TimeTravelZF.CertificateArchiveCallback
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

abbrev testAt (a y : Term n) := Path.ArithmeticRead.Logic.Machine.truth a y

structure State (Δ : List (Formula n)) (w g : Term n) (k : Nat) (r : Fin 6 → Term n)
    (u f x c z y i a : Term n) where
  archive : Ready Δ w g k r u f x c z a
  denial : Challenge Δ w g z y i a


def branch (k : Nat) (r : Fin 6 → Term n) (g u f x c z y i a : Term n) :=
  Challenge.context (cons (entry k r u f x c z (value a)) g) z y i a

def Ready.checked (d : Ready Δ w g k r u f x c z a) :
    Proof Δ (well w (entry k r u f x c z (value a))) :=
  Pattern.formProof (d.toValid.admit (valueOk a w) (valueOk a w) (valueOk a w)).valid (Laws.input k)

def Ready.assumeBranch (d : Ready Δ w g k r u f x c z a)
    (hy : Proof Δ (expression w y)) (scope : Proof Δ (inForm i a)) :
    State Δ w (branch k r g u f x c z y i a) k r u f x c z y i a := by
  let h := Challenge.branch (extendEnv d.checked d.ctx) d.receiver hy scope
  have old := underPrefix (g := g) [Assembly.neg (testAt a y),linksAt (numbers z) y i]
    h.ctx d.checked
  exact ⟨⟨d.toValid,h.ctx,⟨_,old⟩⟩,h⟩

def Ready.recover (d : Ready Δ w g k r u f x c z a)
    (hy : Proof Δ (expression w y))
    (link : Row Δ w g (linksAt (numbers z) y i))
    (p : HistoryRow L Δ w (branch k r g u f x c z y i a) bottom) :
    HistoryRow L Δ w g (testAt a y) := by
  have ctx := extendEnv (Matching.linksOk i (Matching.ready d.receiver hy))
    (extendEnv d.checked d.ctx)
  let out := HistoryRow.byContradiction ctx (truthValid (a := a) hy) p
  exact (out.discharge.discharge.apply (d.found.history L)).apply (link.history L)

end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive