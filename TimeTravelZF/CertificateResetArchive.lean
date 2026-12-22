import TimeTravelZF.CertificateResetChecked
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


open Matching.Reset (frame reset resetOk sameNumbers preserve)

def emptyCode (z : Term n) := Pattern.expr (fun _ : Fin 1 => z) .zero

def emptyCodeOk (hz : Proof Δ (expression w z)) : Proof Δ (expression w (emptyCode z)) :=
  Pattern.exprProof (fun _ : Fin 1 => z) (fun _ => hz) .zero

def numericFrame (z : Term n) := reset z (emptyCode z)

def numericOk (hz : Proof Δ (expression w z)) : Proof Δ (expression w (numericFrame z)) :=
  resetOk hz (emptyCodeOk hz)

def numericRecord (k : Nat) := record (Laws.site k) (.var 6) (.var 7) (.var 8) (.var 9)
  (frame (.var 10) .zero) (.var 11)

def numericLaw (k : Nat) : Proof [] (.imp (Laws.input k) (numericRecord k)) := by
  let p : Proof [Laws.input k] (Laws.input k) := .logical (.premise .zero)
  let e := sameNumbers (Δ := [Laws.input k]) (.var 10) .zero
  exact .impIntro (.conjIntro p.conjLeft (.conjIntro
    (p.conjRight.conjLeft.eqTrans (mapTwo (Partial.Walk.run true) (.refl _) e.symmEq))
    p.conjRight.conjRight))

theorem numericEntry (k : Nat) (r : Fin 6 → Term n) (u f x c z t : Term n) :
    Pattern.form (direct (args r u f x c z t t t)) (numericRecord k) =
      entry k r u f x c (numericFrame z) t := by
  rw [numericRecord,reduce,sameWorld]
  rfl

def Ready.numeric (d : Ready Δ w g k r u f x c z a) :
    Ready Δ w g k r u f x c (numericFrame z) a := by
  let v := d.toValid.admit (valueOk a w) (valueOk a w) (valueOk a w)
  let law := Template.Standard.applyFixed v (fromEnv d.ctx) (numericLaw k)
  refine ⟨{ d.toValid with receiver := numericOk d.receiver },d.ctx,?_⟩
  rw [← numericEntry]
  exact ⟨_,applyRow d.ctx (Pattern.formProof v.valid (numericRecord k)) law.check d.found.check⟩

def State.numeric (s : State Δ w g k r u f x c z y i a) :
    State Δ w g k r u f x c (numericFrame z) y i a :=
  let d := s.denial
  ⟨s.archive.numeric,⟨d.ctx,numericOk d.frame,d.tuple,d.scope,
    preserve d.ctx d.frame d.tuple (emptyCodeOk d.frame) d.matching,d.denied⟩⟩

end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive