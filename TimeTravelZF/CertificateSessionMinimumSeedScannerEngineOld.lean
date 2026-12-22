import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineLift
import TimeTravelZF.CertificateSessionMinimumSeedScannerTransport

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
namespace Engines
variable (E : Engines)
open Safe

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


def arm (k : Nat) (u : Term 2) := PathCode.either 3 (ScannerCode.closed bad (address u)) (E.menu k)

variable {Z : Term 2}

def menuReader (k : Nat) (u : Term 2) (h : Proof Γ (envOk W G))
    (l : Proof Γ (expression W X)) (m : Proof Γ (expression W Y)) (r : Proof Γ (expression W Z))
    (p : Row Γ W G (hit (E.menu k) X Y Z)) :
    Row Γ W G (hit (ScannerCode.scanner (E.arm k u)) X Y Z) := by
  have yes := SeedSymbols.closed (checkedBinary (Δ := Γ) (.binary BookCode.bad (.var 0) (.var 1)))
    (checkedBinary (OpenCode.assemble u))
  have tail := E.valid (Δ := Γ) (Specialize.extra k) (.var (n := 2) 0) (.var 0) (.var 1)
  exact reader h l m r (SeedSymbols.either yes tail) (Bundle.liftRight h yes tail l m r p)

variable {v : Fin 4 → Term 2} (k : Nat) (u : Term 2)
open Safe.Old
def armValid : Proof Γ (symbolOk (.numeral 3) (E.arm k u)) :=
  SeedSymbols.either (SeedSymbols.closed (checkedBinary _) (checkedBinary _))
    (E.valid (Specialize.extra k) _ _ _)

def inner (k : Nat) (u : Term 2) := ScannerCode.scanner (E.arm k u)
def innerValid : Proof Γ (symbolOk (.numeral 3) (E.inner k u)) :=
  SeedSymbols.scanner (E.armValid k u)

set_option maxHeartbeats 150000
attribute [local irreducible] Arithmetic.Certificate.program
def keepOne (ctx : Proof Γ (envOk W G)) (hx : Proof Γ (expression W X))
    (hy : Proof Γ (expression W Y)) (hz : Proof Γ (expression W Z))
    (r : Row Γ W G (hit (.numeral (program (Keep.rule 1))) X Y Z)) :
    Row Γ W G (hit (E.inner k u) X Y Z) := by

    have e := includeRule (p := Keep.rule 1) (q := Specialize.extra k) (.first .here) ctx hx hy hz r
    exact E.menuReader k u ctx hx hy hz (Engines.Lift.bottom E (Specialize.extra k) (.var 0) (.var 1) ctx hx hy hz e)

def firstAt (p : Program 3) (ctx : Proof Γ (envOk W G)) (hx : Proof Γ (expression W X))
    (hy : Proof Γ (expression W Y)) (hz : Proof Γ (expression W Z))
    (r : Row Γ W G (hit (.numeral (program p)) X Y Z)) :
    Accepted Γ W G X Y Z (PathCode.either 3 (ScannerCode.fixedP p) (E.arm k u)) := by
  have h := E.armValid (Γ := Γ) k u
  exact ⟨SeedSymbols.either (fixedSymbol p) h, eitherAt false ctx (fixedSymbol p) h hx hy hz r⟩

def keepTwo (ctx : Proof Γ (envOk W G)) (hx : Proof Γ (expression W X))
    (hy : Proof Γ (expression W Y)) (hz : Proof Γ (expression W Z))
    (r : Row Γ W G (hit (.numeral (program (Keep.rule 2))) X Y Z)) :
    Row Γ W G (hit (E.inner k u) X Y Z) := by

    let l := E.firstAt k u (Keep.rule 2) ctx hx hy hz r
    let m := Safe.wrap ctx hx hy hz TreeScan.unpackRule l
    let n := Safe.wrap ctx hx hy hz TreeScan.witnessRule m
    exact (books ctx hx hy hz transferBooks (derivations ctx hx hy hz n)).yes

def kept (ctx : Proof Γ (envOk W G)) (hx : Proof Γ (expression W X))
    (hy : Proof Γ (expression W Y)) (hz : Proof Γ (expression W Z))
    (r : Row Γ W G (hit (.numeral (program (Keep.rule (keepCount k)))) X Y Z)) :
    Row Γ W G (hit (E.inner k u) X Y Z) := by
  cases k with
  | zero => exact E.keepOne 0 u ctx hx hy hz r
  | succ j => exact E.keepTwo (j+1) u ctx hx hy hz r
variable (ctx : Proof Γ (envOk W G)) (hv : ∀ j, Proof Γ (expression W (v j)))
  (pr : Row Γ W G (Pattern.form (direct v) (Old.check k)))
include ctx hv pr

def oldChild :
    Row Γ W G (chosen (E.inner k u) (Pattern.expr v (Old.child k))) := by
  let x := Pattern.expr v (Old.child k)
  have hx := Pattern.exprProof v hv (Old.child k)
  have h := E.innerValid (Γ := Γ) k u
  have l := probeOk h (Pattern.exprProof (fun _ : Fin 1 => x) (fun _ => hx) (TreeScan.lhs (.var 0)))
  have r := probeOk h (Pattern.exprProof (fun _ : Fin 1 => x) (fun _ => hx) (TreeScan.rhs (.var 0)))
  let nz := Old.apply k ctx hv pr l r (baseLive k)
  let pass := Old.apply k ctx hv pr l r (basePass k)
  let full := Engines.Lift.bottom E (Specialize.extra k) (.var 0) (.var 1) ctx hx l r pass
  exact accept ctx h hx nz (E.menuReader k u ctx hx l r full)

def oldChosen :
    Row Γ W G (chosen (E.inner k u) (Pattern.expr v (tree k))) := by
  let x := Pattern.expr v (tree k)
  have hx := Pattern.exprProof v hv (tree k)
  have h := E.innerValid (Γ := Γ) k u
  have leftOk := Pattern.exprProof (fun _ : Fin 1 => x) (fun _ => hx) (TreeScan.lhs (.var 0))
  have l := probeOk h leftOk
  have r := probeOk h (Pattern.exprProof (fun _ : Fin 1 => x) (fun _ => hx) (TreeScan.rhs (.var 0)))
  let eq := rebase ctx h leftOk (Pattern.exprProof v hv (Old.child k)) (childRow k ctx hv pr) (E.oldChild k u ctx hv pr)

  let pass := Old.apply k ctx hv pr l r (rootPass k)
  have ok := hitOk (fixedSymbol (Keep.rule (keepCount k))) hx l r
  let fired : Row Γ W G (hit (.numeral (program (Keep.rule (keepCount k)))) x
      (probe (E.inner k u) (left x)) (probe (E.inner k u) (right x))) := by
    cases k <;> exact ⟨_,applyRow ctx ok pass.check eq.check⟩
  exact accept ctx h hx (liveRow k ctx hv pr) (E.kept k u ctx hx l r fired)

def oldResult :
    Row Γ W G (reads (E.inner k u) (Pattern.expr v (tree k)) (Pattern.expr v (dst k))) :=
  enter ctx (E.innerValid k u) (Pattern.exprProof v hv (tree k)) (Pattern.exprProof v hv (dst k))
    (sameRow k ctx hv pr) (E.oldChosen k u ctx hv pr)

omit ctx hv pr

variable {p a' z l : Term 2}

def oldRead (env : Proof Γ (envOk W G)) (hp : Proof Γ (expression W p)) (ha : Proof Γ (expression W a'))
    (hz : Proof Γ (expression W z)) (hl : Proof Γ (expression W l))
    (prem : Row Γ W G (Pattern.form (direct (RootCut.four p a' z l)) (Old.check k))) :
    let xs := RootCut.four p a' z l
    Row Γ W G (reads (E.inner k u) (Pattern.expr xs (tree k)) (Pattern.expr xs (dst k))) :=
  E.oldResult k u env (fourOk hp ha hz hl) prem

def promote (k : Nat) (u : Term 2) (ctx : Proof Γ (envOk W G))
    (hx : Proof Γ (expression W X)) (hy : Proof Γ (expression W Y))
    (h : Row Γ W G (reads (ScannerCode.scanner (E.arm k u)) X Y)) :
    Row Γ W G (reads (E.guardedScan k u) X Y) := by
  let S : Slot 2 := ⟨promoteSpace.width, fun | 0 => E.arm k u | _+1 => PathCode.table (address u), fun _ => .zero⟩
  have ok : S.Good Γ := by
    intro j
    cases j with
    | zero =>
      exact SeedSymbols.either (SeedSymbols.closed (checkedBinary _) (checkedBinary _))
        (E.valid (Specialize.extra k) _ _ _)
    | succ => exact SeedSymbols.table (checkedBinary _)
  have cap : Promotion S := promoteSpace.fits _ (Nat.le_refl _)
  let i : Fin S.arity := ⟨0,Nat.lt_trans (by decide : 0 < 3) cap.scan.wide⟩
  let p := Slot.marker S.arity
  let q := S.auxiliary i
  have left : S.compiled Γ (E.arm k u) p := by unfold Slot.compiled p; rw [Slot.replaceMarker]; exact .refl _
  have right : S.compiled Γ (PathCode.table (address u)) q := by
    unfold Slot.compiled q
    rw [Slot.replaceAuxiliary]
    exact .refl _
  have src := LaunchCode.scanner cap.plain left
  have dst := LaunchCode.full cap.plain left right
  have v := directValid (xs := Scan.slots X Y) (Fin.cases hx (Fin.cases hy (fun j => Fin.elim0 j)))
  let pr := (promoteRule cap.scan p q).run ok v (ClaimCode.Path.fromEnv ctx)
  let t := Template.Row.cast pr (Template.pairMove 3
    (readWord cap.check src X Y) (readWord cap.check dst X Y)).symmEq

  have sy := SeedSymbols.move (Bridge.checkCode cap.check dst) (Slot.valid ok (checkAt (FixedBook.full p q)))
  have rd := applicationOk sy (consArgs hx (consArgs hy (nilArgs W)))
  have wd := equalsOk rd (Pattern.exprProof (fun j : Fin 0 => Fin.elim0 j) (fun j : Fin 0 => Fin.elim0 j) .one)
  exact ⟨_,applyRow ctx wd t.check h.check⟩

end Engines
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
