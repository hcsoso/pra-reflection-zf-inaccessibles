import TimeTravelZF.CertificateSessionMinimumSeedScannerOld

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

def rebaseRule {S : Slot 2} (gt : 3 < S.arity) (p : Program 3) :
    Procedure S (m := 2) [] (.imp (.eq (.var 0) (.var 1))
      (.imp (TreeScan.accepted p (.var 1)) (TreeScan.accepted p (.var 0)))) :=
  .impIntro (.impIntro (.chainEq gt (.unary gt (TreeScan.scan p)
    (.logical (.premise (.succ .zero)))) (.logical (.premise .zero))))

def rebase (ctx : Proof Γ (envOk W G)) (hu : Proof Γ (symbolOk (.numeral 3) U))
    (hx : Proof Γ (expression W X)) (hy : Proof Γ (expression W Y))
    (same : Row Γ W G (equals X Y)) (ok : Row Γ W G (chosen U Y)) :
    Row Γ W G (chosen U X) := by
  let S := entrySlot U
  let p := Slot.marker S.arity
  have e : S.compiled Γ U p := by unfold Slot.compiled p; rw [Slot.replaceMarker]; exact .refl _
  have cap : EntryRoom S := entrySpace.fits _ (Nat.le_refl _)
  let σ := Scan.slots X Y
  let v := directValid (xs := σ) (Fin.cases hx (Fin.cases hy (fun j => Fin.elim0 j)))
  let pr := (rebaseRule cap.scan.wide p).run (fun _ => hu) v (ClaimCode.Path.fromEnv ctx)
  let r := Template.Row.cast pr (pairMove 3 (.refl (equals X Y))
    (pairMove 3 (acceptedEq cap e σ 1) (acceptedEq cap e σ 0))).symmEq
  have wd := chosenOk hu hx
  exact ⟨_,applyRow ctx wd (applyRow ctx (arrowOk (chosenOk hu hy) wd) r.check same.check) ok.check⟩

def armValid : Proof Γ (symbolOk (.numeral 3) (arm k u)) :=
  SeedSymbols.either (SeedSymbols.closed (checkedBinary _) (checkedBinary _))
    (Safe.valid (Specialize.extra k) _ _ _)

def inner (k : Nat) (u : Term 2) := ScannerCode.scanner (arm k u)
def innerValid : Proof Γ (symbolOk (.numeral 3) (inner k u)) :=
  SeedSymbols.scanner (armValid k u)

variable {Z : Term 2}

def includeRule {p q : Program 3} (incl : Includes p q)
    (ctx : Proof Γ (envOk W G)) (hx : Proof Γ (expression W X))
    (hy : Proof Γ (expression W Y)) (hz : Proof Γ (expression W Z))
    (r : Row Γ W G (hit (.numeral (program p)) X Y Z)) :
    Row Γ W G (hit (.numeral (program q)) X Y Z) := by
  let A (s : Program 3) : Formula 3 := .eq (.ternary s (.var 0) (.var 1) (.var 2)) .one
  let e : Proof [] (.imp (A p) (A q)) := .impIntro (incl.apply (.logical (.premise .zero)))
  let v := directValid (xs := args3 X Y Z)
    (Fin.cases hx (Fin.cases hy (Fin.cases hz (fun j => Fin.elim0 j))))
  let pr := Template.Standard.applyFixed v (ClaimCode.Path.fromEnv ctx) e
  exact ⟨_,applyRow ctx (Pattern.formProof v.valid (A q)) pr.check r.check⟩

set_option maxHeartbeats 150000
attribute [local irreducible] Arithmetic.Certificate.program
def keepOne (ctx : Proof Γ (envOk W G)) (hx : Proof Γ (expression W X))
    (hy : Proof Γ (expression W Y)) (hz : Proof Γ (expression W Z))
    (r : Row Γ W G (hit (.numeral (program (Keep.rule 1))) X Y Z)) :
    Row Γ W G (hit (inner k u) X Y Z) := by

    have e := includeRule (p := Keep.rule 1) (q := Specialize.extra k) (.first .here) ctx hx hy hz r
    exact menuReader k u ctx hx hy hz (Lift.bottom (Specialize.extra k) (.var 0) (.var 1) ctx hx hy hz e)

def firstAt (p : Program 3) (ctx : Proof Γ (envOk W G)) (hx : Proof Γ (expression W X))
    (hy : Proof Γ (expression W Y)) (hz : Proof Γ (expression W Z))
    (r : Row Γ W G (hit (.numeral (program p)) X Y Z)) :
    Accepted Γ W G X Y Z (PathCode.either 3 (ScannerCode.fixedP p) (arm k u)) := by
  have h := armValid (Γ := Γ) k u
  exact ⟨SeedSymbols.either (fixedSymbol p) h, eitherAt false ctx (fixedSymbol p) h hx hy hz r⟩

def keepTwo (ctx : Proof Γ (envOk W G)) (hx : Proof Γ (expression W X))
    (hy : Proof Γ (expression W Y)) (hz : Proof Γ (expression W Z))
    (r : Row Γ W G (hit (.numeral (program (Keep.rule 2))) X Y Z)) :
    Row Γ W G (hit (inner k u) X Y Z) := by

    let l := firstAt k u (Keep.rule 2) ctx hx hy hz r
    let m := wrap ctx hx hy hz TreeScan.unpackRule l
    let n := wrap ctx hx hy hz TreeScan.witnessRule m
    exact (books ctx hx hy hz transferBooks (derivations ctx hx hy hz n)).yes

def kept (ctx : Proof Γ (envOk W G)) (hx : Proof Γ (expression W X))
    (hy : Proof Γ (expression W Y)) (hz : Proof Γ (expression W Z))
    (r : Row Γ W G (hit (.numeral (program (Keep.rule (keepCount k)))) X Y Z)) :
    Row Γ W G (hit (inner k u) X Y Z) := by
  cases k with
  | zero => exact keepOne 0 u ctx hx hy hz r
  | succ j => exact keepTwo (j+1) u ctx hx hy hz r

end Safe
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
