import TimeTravelZF.CertificateArchiveTransport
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


def claimLink (d z t : Term n) :=
  Formula.conj (compatible (sourceF d) t) (agreement (frameOf d) z (sourceF d) t)

/-- A copy can have a different private frame and source formula.
Compose both comparisons through the address named by the claim. -/
def reconnect (h : Proof Δ (inputAt G u f x c d)) (p : Proof Δ (claimLink d z t)) :
    Proof Δ (record G u f x c z t) := by
  let l := h.conjRight.conjRight
  exact .conjIntro (.conjIntro h.conjLeft h.conjRight.conjLeft)
    (.conjIntro (l.conjRight.eqTrans p.conjRight) (Links.join l.conjLeft p.conjLeft))

def sourceInput (k : Nat) :=
  inputAt (Laws.site k) (.var 6) (.var 7) (.var 8) (.var 9) (.var 12)
def evidence : Formula 14 := claimLink (.var 12) (.var 10) (.var 11)
def initial (k : Nat) :
    Proof [] (.imp (sourceInput k) (.imp evidence (Laws.input k))) :=
  .impIntro (.impIntro (reconnect (G := Laws.site k) (u := .var 6) (f := .var 7)
    (x := .var 8) (c := .var 9) (d := .var 12) (z := .var 10) (t := .var 11)
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

def arrival (k : Nat) (r : Fin 6 → Term n) (u f x c d : Term n) :=
  Pattern.form (direct (args r u f x c d d d d)) (sourceInput k)

theorem reduceArrival (σ : Pattern.Slots n m) (M : Site m) (U F X C D : Term m) :
    Pattern.form σ (inputAt M U F X C D) =
      arrival M.level (fun i => Pattern.expr (σ 0) (world M i))
        (Pattern.expr (σ 0) U) (Pattern.expr (σ 0) F) (Pattern.expr (σ 0) X)
        (Pattern.expr (σ 0) C) (Pattern.expr (σ 0) D) := by
  rfl

theorem atArrival (k : Nat) (r : Fin 6 → Term n) (u f x c z t d : Term n) :
    Pattern.form (direct (args r u f x c z t d t)) (sourceInput k) =
      arrival k r u f x c d := by
  rw [sourceInput,reduceArrival,sameWorld]
  rfl

def agreesAt (d z t : Term n) := Pattern.form (direct
    (Fin.cases d (Fin.cases z (Fin.cases t Fin.elim0)))) (claimLink (.var 0) (.var 1) (.var 2))

theorem atEvidence (r : Fin 6 → Term n) (u f x c z t d : Term n) :
    Pattern.form (direct (args r u f x c z t d t)) evidence = agreesAt d z t := by
  rfl

end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive