import TimeTravelZF.CertificateArchiveReconnect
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
set_option maxHeartbeats 320000


open Template (Row)
open Path.ArithmeticRead (direct directValid)
open Path (unary fromEnv)
open SourceProgram (value valueOk)
variable {w g : Term n}

namespace Descent
variable {k : Nat} {r : Fin 6 → Term n}

open Nested.Shelf.Store (frameOf)
open Provenance (inputAt)
variable {m : Nat} {d : Term n}


structure Copied (Δ : List (Formula n)) (w g : Term n) (k : Nat)
    (r : Fin 6 → Term n) (u f x c d : Term n) where
  fields : Valid Δ w r u f x c d
  row : Row Δ w g (arrival k r u f x c d)

def decode (σ : Pattern.Slots n m) (M : Site m) (U F X C D : Term m)
    (v : Pattern.Valid Δ w σ) (h : Row Δ w g (Pattern.form σ (inputAt M U F X C D))) :
    Copied Δ w g M.level (fun i => Pattern.expr (σ 0) (world M i))
      (Pattern.expr (σ 0) U) (Pattern.expr (σ 0) F) (Pattern.expr (σ 0) X)
      (Pattern.expr (σ 0) C) (Pattern.expr (σ 0) D) := by
  rw [reduceArrival] at h
  exact ⟨⟨fun i => Pattern.exprProof _ (v 0) (world M i),Pattern.exprProof _ (v 0) U,
    Pattern.exprProof _ (v 0) F,Pattern.exprProof _ (v 0) X,Pattern.exprProof _ (v 0) C,
    Pattern.exprProof _ (v 0) D⟩,h⟩

def Copied.start (p : Copied Δ w g k r u f x c d)
    (ctx : Proof Δ (envOk w g)) (hz : Proof Δ (expression w z))
    (e : Row Δ w g (agreesAt d z (value a))) : Ready Δ w g k r u f x c z a := by
  let base : Valid Δ w r u f x c z := { p.fields with receiver := hz }
  let v := base.admit (valueOk a w) p.fields.receiver (valueOk a w)
  have out := eliminate v ctx (initial k) (by rw [atArrival]; exact p.row)
    (by rw [atEvidence]; exact e)
  rw [fixedInput] at out
  exact ⟨base,ctx,out⟩

end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive