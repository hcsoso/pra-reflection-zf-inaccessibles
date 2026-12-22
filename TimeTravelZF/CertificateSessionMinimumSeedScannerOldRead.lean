import TimeTravelZF.CertificateSessionMinimumSeedScannerKeep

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


variable (ctx : Proof Γ (envOk W G)) (hv : ∀ j, Proof Γ (expression W (v j)))
  (pr : Row Γ W G (Pattern.form (direct v) (Old.check k)))
include ctx hv pr

def oldChild :
    Row Γ W G (chosen (inner k u) (Pattern.expr v (Old.child k))) := by
  let x := Pattern.expr v (Old.child k)
  have hx := Pattern.exprProof v hv (Old.child k)
  have h := innerValid (Γ := Γ) k u
  have l := probeOk h (Pattern.exprProof (fun _ : Fin 1 => x) (fun _ => hx) (TreeScan.lhs (.var 0)))
  have r := probeOk h (Pattern.exprProof (fun _ : Fin 1 => x) (fun _ => hx) (TreeScan.rhs (.var 0)))
  let nz := Old.apply k ctx hv pr l r (baseLive k)
  let pass := Old.apply k ctx hv pr l r (basePass k)
  let full := Lift.bottom (Specialize.extra k) (.var 0) (.var 1) ctx hx l r pass
  exact accept ctx h hx nz (menuReader k u ctx hx l r full)

def oldChosen :
    Row Γ W G (chosen (inner k u) (Pattern.expr v (tree k))) := by
  let x := Pattern.expr v (tree k)
  have hx := Pattern.exprProof v hv (tree k)
  have h := innerValid (Γ := Γ) k u
  have leftOk := Pattern.exprProof (fun _ : Fin 1 => x) (fun _ => hx) (TreeScan.lhs (.var 0))
  have l := probeOk h leftOk
  have r := probeOk h (Pattern.exprProof (fun _ : Fin 1 => x) (fun _ => hx) (TreeScan.rhs (.var 0)))
  let eq := rebase ctx h leftOk (Pattern.exprProof v hv (Old.child k)) (childRow k ctx hv pr) (oldChild k u ctx hv pr)

  let pass := Old.apply k ctx hv pr l r (rootPass k)
  have ok := hitOk (fixedSymbol (Keep.rule (keepCount k))) hx l r
  let fired : Row Γ W G (hit (.numeral (program (Keep.rule (keepCount k)))) x
      (probe (inner k u) (left x)) (probe (inner k u) (right x))) := by
    cases k <;> exact ⟨_,applyRow ctx ok pass.check eq.check⟩
  exact accept ctx h hx (liveRow k ctx hv pr) (kept k u ctx hx l r fired)

def oldResult :
    Row Γ W G (reads (inner k u) (Pattern.expr v (tree k)) (Pattern.expr v (dst k))) :=
  enter ctx (innerValid k u) (Pattern.exprProof v hv (tree k)) (Pattern.exprProof v hv (dst k))
    (sameRow k ctx hv pr) (oldChosen k u ctx hv pr)

omit ctx hv pr

variable {p a' z l : Term 2}

def fourOk (hp : Proof Γ (expression W p)) (ha : Proof Γ (expression W a'))
    (hz : Proof Γ (expression W z)) (hl : Proof Γ (expression W l)) :
    ∀ j, Proof Γ (expression W (RootCut.four p a' z l j)) :=
  Fin.cases hp (Fin.cases ha (Fin.cases hz (Fin.cases hl (fun j => Fin.elim0 j))))

def oldRead (env : Proof Γ (envOk W G)) (hp : Proof Γ (expression W p)) (ha : Proof Γ (expression W a'))
    (hz : Proof Γ (expression W z)) (hl : Proof Γ (expression W l))
    (prem : Row Γ W G (Pattern.form (direct (RootCut.four p a' z l)) (Old.check k))) :
    let xs := RootCut.four p a' z l
    Row Γ W G (reads (inner k u) (Pattern.expr xs (tree k)) (Pattern.expr xs (dst k))) :=
  oldResult k u env (fourOk hp ha hz hl) prem

def oldWidth (env : Proof Γ (envOk W G)) (hp : Proof Γ (expression W p)) (ha : Proof Γ (expression W a'))
    (hz : Proof Γ (expression W z)) (hl : Proof Γ (expression W l))
    (prem : Row Γ W G (Pattern.form (direct (RootCut.four p a' z l)) (Old.check k))) :
    Row Γ W G (Pattern.form (direct (RootCut.four p a' z l)) (WidthScan.valid (tree k) .zero)) :=
  Old.widthRow k env (fourOk hp ha hz hl) prem

end Safe
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
