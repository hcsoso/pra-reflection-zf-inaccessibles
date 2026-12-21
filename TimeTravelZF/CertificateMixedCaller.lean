import TimeTravelZF.CertificateMixedRedirect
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


open Track.Batch (refAt images)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot)
variable {i y : Term n}
namespace Redirect

def slotsFor (r : Fin 6 → Term n) (u f x c z a : Term n) :=
  args r u f x c z (value (cons .one a)) (value a) (value a)

def delivered (k : Nat) (r : Fin 6 → Term n) (u f x c z a : Term n) :=
  Pattern.form (direct (slotsFor r u f x c z a)) (output k)

def redirect (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (Bounds.inForm i a))
    (v : Valid Δ w r u f x c z) (row : Row Δ w g (reply k r u f x c z a)) :
    Row Δ w g (delivered k r u f x c z a) := by
  let σ := slotsFor r u f x c z a
  let h := v.admit (valueOk (cons .one a) w) (valueOk a w) (valueOk a w)
  let e := Pattern.exprProof σ (h.valid 0)
  have test : Row Δ w g (Pattern.form (direct (data k σ)) SourceProgram.Checked.MixedRead.Build.relation) :=
    SourceProgram.Checked.MixedRead.Build.specialize ctx ok (e (original (.var 9))) (e (snapshot k (.var 2) (.var 3)))
      (e (objects (.var 9))) (e (Env.obj (.var 10)))
  rw [← compareEq] at test
  let right := Template.Standard.applyFixed h (fromEnv ctx) (law k)
  exact ⟨_,applyRow ctx (Pattern.formProof h.valid (output k))
    (applyRow ctx (Pattern.formProof h.valid (.imp (mixedAt k) (output k))) right.check row.check)
    test.check⟩

end Redirect

def Funded.oldCaller {Ξ : List (Formula 2)} {w g C page src pos u f x c z y i a : Term 2}
    {r : Fin 6 → Term 2} (d : Funded Ξ w g C page src pos k r u f x c z y i (cons .one a)) :
    Row Ξ w g (Redirect.delivered k r u f x c z a) :=
  Redirect.redirect d.denial.ctx d.negative.scope d.archive.toValid d.negative.target

end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive