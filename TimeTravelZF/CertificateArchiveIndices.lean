import TimeTravelZF.CertificateArchiveFields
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


variable {m : Nat}

def world (G : Site m) : Fin 6 → Term m :=
  Fin.cases G.budget (Fin.cases G.table (Fin.cases G.pages
    (Fin.cases G.board (Fin.cases G.log (fun _ => G.bound)))))

theorem reduce (σ : Pattern.Slots n m) (M : Site m) (U F X C Z T : Term m) :
    Pattern.form σ (record M U F X C Z T) =
      entry M.level (fun i => Pattern.expr (σ 0) (world M i))
        (Pattern.expr (σ 0) U) (Pattern.expr (σ 0) F) (Pattern.expr (σ 0) X)
        (Pattern.expr (σ 0) C) (Pattern.expr (σ 0) Z) (Pattern.expr (σ 0) T) := by
  rfl


theorem sameWorld (k : Nat) (r : Fin 6 → Term n) (u f x c z t a b : Term n) :
    (fun i => Pattern.expr (direct (args r u f x c z t a b) 0) (world (Laws.site k) i)) = r := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)))))) i

theorem fixedInput (k : Nat) (r : Fin 6 → Term n) (u f x c z t a b : Term n) :
    Pattern.form (direct (args r u f x c z t a b)) (Laws.input k) = entry k r u f x c z t := by
  rw [Laws.input,reduce,sameWorld]
  rfl

theorem fixedLeft (k : Nat) (r : Fin 6 → Term n) (u f x c z t a b : Term n) :
    Pattern.form (direct (args r u f x c z t a b)) (Laws.output k lhs (.var 12)) =
      entry k r u (first f) (first x) (first c) z a := by
  rw [Laws.output,reduce,sameWorld]
  rfl

theorem fixedRight (k : Nat) (r : Fin 6 → Term n) (u f x c z t a b : Term n) :
    Pattern.form (direct (args r u f x c z t a b)) (Laws.output k rhs (.var 13)) =
      entry k r u (second f) (second x) (second c) z b := by
  rw [Laws.output,reduce,sameWorld]
  rfl

theorem fixedChild (k : Nat) (r : Fin 6 → Term n) (u f x c z t a b : Term n) :
    Pattern.form (direct (args r u f x c z t a b)) (Laws.opened k) =
      entry k r (Matching.extend u (first x)) (tail f) (second x) (first c)
        (Matching.extend z (first x)) a := by
  rw [Laws.opened,reduce,sameWorld]
  rfl

end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive