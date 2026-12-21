import TimeTravelZF.CertificateArchiveSteps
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
set_option maxHeartbeats 140000


open Template (Row)
open Path.ArithmeticRead (direct directValid)
open Path (unary fromEnv)
open SourceProgram (value valueOk)
variable {w g : Term n}

namespace Descent
variable {k : Nat} {r : Fin 6 → Term n}

open Path.ArithmeticRead.Logic.Machine.Denied (Challenge)
open TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Compare (same smaller data)
open TreeScan.Travel.Agreement.ProofTree.Depth.Truth (holds)
variable {i y : Term n} {L : HistoryInduction.Language}

def readRecord (h : Proof Δ (record G u f x c z t)) : Proof Δ (holds z t) :=
  Truth.change h.conjRight.conjLeft (Archive.read h.conjLeft.conjLeft.conjLeft h.conjLeft.conjRight)

def law (k : Nat) : Proof [] (.imp (Laws.input k) (holds (.var 10) (.var 11))) :=
  .impIntro (readRecord (G := Laws.site k) (u := .var 6) (f := .var 7) (x := .var 8)
    (c := .var 9) (.logical (.premise .zero)))

theorem holdsEq {m : Nat} (σ : Pattern.Slots n m) (U F : Term m) :
    Pattern.form σ (holds U F) = actual (Pattern.expr (σ 0) U) (Pattern.expr (σ 0) F) := by
  unfold actual holds
  refine (reduceFact σ (Partial.Walk.code U F)).trans ?_
  exact (reduceFact (m := 2) (fun _ => slots (Pattern.expr (σ 0) U) (Pattern.expr (σ 0) F))
    (Partial.Walk.code (.var 0) (.var 1))).symm

def Ready.read (d : Ready Δ w g k r u f x c z a) : Row Δ w g (atSource z a) := by
  let v := d.toValid.admit (valueOk a w) (valueOk a w) (valueOk a w)
  have h := Template.Standard.applyFixed v (fromEnv d.ctx) (law k)
  have out := applyRow d.ctx (Pattern.formProof v.valid (holds (.var 10) (.var 11)))
    h.check d.found.check
  rw [holdsEq] at out
  exact ⟨_,out⟩

def Ready.equality (d : Ready Δ w g k r u f x c z (same a b))
    (h : Challenge Δ w g z y i (same a b)) : Template.HistoryRow L Δ w g bottom :=
  h.finish (sameRead (data h) h.scope d.read) L

def Ready.inequality (d : Ready Δ w g k r u f x c z (smaller a b))
    (h : Challenge Δ w g z y i (smaller a b)) : Template.HistoryRow L Δ w g bottom :=
  h.finish (smallerRead (data h) h.scope d.read) L

end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive