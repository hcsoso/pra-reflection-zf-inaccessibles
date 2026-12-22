import TimeTravelZF.CertificateSessionMinimumSeedScannerOldRead

import TimeTravelZF.CertificateSessionMinimumSeedScannerSafe

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Coding Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

open Transfer


open TreeScan.Travel.Inputs.Test (termEq)
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
namespace Safe

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open ScanTable
open Template (Ambient Row)


open TreeScan.Travel (pair fst snd)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate (leftField rightField)


open ScannerCode (includeBooks basics literals fixedP)
open Aux Aux.Replay
variable {w g x a b c : Term n}


open ScanTable.FixedLookup
open SeedSymbols
open TreeScan
open Slot (compiled)
variable {Γ : List (Formula 2)} {W G X Y : Term 2}

open Script.Scan (nonzeroTerm)
open Template (pairMove)
open ClaimCode.Path.ArithmeticRead (direct)
variable {y : Term n} {U : Term 2}


variable {v : Fin 4 → Term 2} (k : Nat) (u : Term 2)
open Old



def renderLaw : Proof [] (.imp (Old.check k)
    (ObjectWalk.DiagonalRead.accepts .zero (TreeScan.rendered (.var 1)))) :=
  .impIntro (WidthScan.Compiler.render (Proof.conjLeft
    (Inaccessible.Theory.conclusionEnd k _ _ (.logical (.premise .zero)))))

variable {p a' z l : Term 2}

def oldAccept (env : Proof Γ (envOk W G)) (hp : Proof Γ (expression W p)) (ha : Proof Γ (expression W a'))
    (hz : Proof Γ (expression W z)) (hl : Proof Γ (expression W l))
    (prem : Row Γ W G (Pattern.form (direct (RootCut.four p a' z l)) (Old.check k))) :
    Row Γ W G (Pattern.form (direct (RootCut.four p a' z l)) (ObjectWalk.DiagonalRead.accepts .zero (TreeScan.rendered (.var 1)))) :=
  let v := directValid (xs := RootCut.four p a' z l) (fourOk hp ha hz hl)
  let pr := Template.Standard.applyFixed v (ClaimCode.Path.fromEnv env) (renderLaw k)
  ⟨_,applyRow env (Pattern.formProof v.valid _) pr.check prem.check⟩

end Safe
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
