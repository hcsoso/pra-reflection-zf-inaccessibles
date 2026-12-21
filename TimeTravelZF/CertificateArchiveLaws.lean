import TimeTravelZF.CertificateArchiveInversion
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


namespace Laws
variable (k : Nat)

def site : Site 14 := ⟨k,.var 0,.var 1,.var 2,.var 3,.var 4,.var 5⟩
def input := record (site k) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11)
def output (π : Term 14 → Term 14) (a : Term 14) :=
  record (site k) (.var 6) (π (.var 7)) (π (.var 8)) (π (.var 9)) (.var 10) a
def opened := record (site k) (Env.extended true (.var 6) (lhs (.var 8)))
  (tl (.var 7)) (rhs (.var 8)) (lhs (.var 9)) (Env.extended true (.var 10) (lhs (.var 8))) (.var 12)

def both : Proof [] (.imp (input k) (.imp (.eq (.var 11) (joinCode 9 (.var 12) (.var 13)))
    (.conj (output k lhs (.var 12)) (output k rhs (.var 13))))) :=
  .impIntro (.impIntro (invertPair (G := site k) (u := .var 6) (f := .var 7)
    (x := .var 8) (c := .var 9) (z := .var 10) (a := .var 12) (b := .var 13)
    (align (t := .var 11) (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

def child : Proof [] (.imp (input k) (.imp (.eq (.var 11) (tagTerm 11 (.var 12))) (opened k))) :=
  .impIntro (.impIntro (invertExists (G := site k) (u := .var 6) (f := .var 7)
    (x := .var 8) (c := .var 9) (z := .var 10) (a := .var 12)
    (align (t := .var 11) (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

end Laws
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive