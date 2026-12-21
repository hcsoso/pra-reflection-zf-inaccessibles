import TimeTravelZF.CertificateMixedApply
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

def original (c : Term n) := sourceF (refAt (fst (Cert.pointer c)))
def objects (c : Term n) := images (fst (Cert.pointer c))

def mixedCheck (G : Site n) (c z a : Term n) :=
  SourceProgram.Checked.MixedRead.Build.atPair (original c) a (snapshot G.level G.pages G.board) (objects c) (Env.obj z)

def change (h : Proof Δ (destination G u f x c z a))
    (test : Proof Δ (mixedCheck G c z a)) :
    Proof Δ (NumericBridge.Tower.destination G z a x c) := by
  let call := h.conjLeft
  let old := call.conjLeft.conjLeft
  have shape := Links.join old.conjRight.conjLeft (Signature.reverse h.conjRight.conjLeft)
  have link := old.conjRight.conjRight.conjLeft.eqTrans h.conjRight.conjRight.symmEq
  exact .conjIntro (.conjIntro (.conjIntro old.conjLeft
    (.conjIntro shape (.conjIntro link (test.impElim shape)))) call.conjLeft.conjRight) call.conjRight

def mixedAt (k : Nat) := mixedCheck (Laws.site k) (.var 9) (.var 10) (.var 12)
def output (k : Nat) := NumericBridge.Tower.destination (Laws.site k) (.var 10) (.var 12) (.var 8) (.var 9)
def law (k : Nat) : Proof [] (.imp (goal k) (.imp (mixedAt k) (output k))) :=
  .impIntro (.impIntro (change (G := Laws.site k) (u := .var 6) (f := .var 7)
    (x := .var 8) (c := .var 9) (z := .var 10) (a := .var 12)
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

def data (k : Nat) (σ : Fin 14 → Term n) :=
  SourceProgram.Checked.MixedRead.Build.inputs (Pattern.expr σ (original (.var 9))) (σ 12)
    (Pattern.expr σ (snapshot k (.var 2) (.var 3)))
    (Pattern.expr σ (objects (.var 9))) (Pattern.expr σ (Env.obj (.var 10)))

theorem compareEq (k : Nat) (σ : Fin 14 → Term n) :
    Pattern.form (direct σ) (mixedAt k) = Pattern.form (direct (data k σ)) SourceProgram.Checked.MixedRead.Build.relation := by
  rfl

end Redirect
end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive