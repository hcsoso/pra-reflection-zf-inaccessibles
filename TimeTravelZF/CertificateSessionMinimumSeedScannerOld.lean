import TimeTravelZF.CertificateSessionMinimumSeedScannerAccept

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

open ClaimCode.Path.ArithmeticRead (direct)
open Script.Scan (nonzeroTerm)
open Inaccessible.Theory.Compile.TowerReplay (reuseEq)
open Inaccessible
namespace Old
variable (k : Nat) (u : Term 2)

def input : Formula 6 := .eq (.binary (Theory.check k) (.var 0) (.var 1)) .one
def leaf := Term.binary (Denial.compile k) (.var (n := 6) 0) (.var 1)
def baseCtx := deniedCtx (rendered (.var (n := 6) 1)) (Denial.context k)
def newCtx := deniedCtx (rendered (.var (n := 6) 1)) (push (.var 2) (Denial.context k))
def root := Specialize.oldTree k (.var 0) (.var 1) (newCtx k)
def keepCount : Nat := if k = 0 then 1 else 2

def checkedOld : Proof [input k] (Denial.input k (.var 0) (.var 1)) :=
  Denial.prepare k (.logical (.premise .zero))

def checkedNew : Proof [input k] (Transfer.checked
    (eitherP (Keep.rule 2) (Specialize.extra k)) .zero (root k) (newCtx k)) :=
  Specialize.weaken k (.second (.second .here)) (.second (.first .here)) (.first .here)
    (.var 2) (checkedOld k)

def baseLive : Proof [] (.imp (input k) (nonzeroTerm (leaf k))) :=
  .impIntro (TreeScan.liveOf (TreeScan.recover (checkedOld k).conjLeft).conjRight)

def basePass : Proof [] (.imp (input k)
    (.eq (.ternary (Specialize.extra k) (leaf k) (.var 4) (.var 5)) .one)) :=
  .impIntro (Includes.apply (.second .here)
    ((reuseEq _ _ _ _).eqTrans (TreeScan.recover (checkedOld k).conjLeft).conjRight))

def rootLive : Proof [] (.imp (input k) (nonzeroTerm (root k))) :=
  .impIntro (TreeScan.liveOf (TreeScan.recover (checkedNew k).conjLeft).conjRight)

def rootCtx : Proof [] (.imp (input k) (.eq (TreeScan.ctx (root k)) (newCtx k))) :=
  .impIntro (TreeScan.recover (checkedNew k).conjLeft).conjLeft

def rootWidth : Proof [] (.imp (input k) (WidthScan.valid (root k) .zero)) :=
  .impIntro (checkedNew k).conjRight

def rootChild : Proof [] (.imp (input k) (.eq (TreeScan.lhs (root k)) (leaf k))) :=
  .impIntro (cellLeft _ _ _ _ _)

def included : Proof [input k] (Keep.included (newCtx k) (keepCount k) (baseCtx k)) := by
  cases k with
  | zero => exact Keep.cons (m := 0) (presentHead _ _) (.refl _)
  | succ j =>
    exact Keep.cons (m := 1) (presentHead _ _)
      (Keep.cons (m := 0) (presentTail _ (presentTail _ (presentHead _ _))) (.refl _))

def rootPass : Proof [] (.imp (input k) (.imp (.eq (.var 4) .one)
    (.eq (.ternary (Keep.rule (keepCount k)) (root k) (.var 4) (.var 5)) .one))) := by
  have ctx := (TreeScan.recover (checkedOld k).conjLeft).conjLeft
  refine .impIntro (.impIntro ?_)
  exact (Keep.test (keepCount k) (root k) (baseCtx k) (newCtx k) (leaf k) (.var 4) (.var 5)
    (cellArgument _ _ _ _ _ _) (cellContext _ _ _ _ _) (cellLeft _ _ _ _ _)).intro
    (.conjIntro (.refl _) (.conjIntro (PRA.under _ ctx)
      (.conjIntro (.logical (.premise .zero)) (PRA.under _ (included k)))))

def xs (v : Fin 4 → Term n) (y z : Term n) : Fin 6 → Term n :=
  Fin.cases (v 0) (Fin.cases (v 1) (Fin.cases (v 2) (Fin.cases (v 3) (Scan.slots y z))))

def check : Formula 4 := .eq (.binary (Theory.check k) (.var 0) (.var 1)) .one
def dst := deniedCtx (rendered (.var (n := 4) 1)) (push (.var 2) (Denial.context k))
def tree := Specialize.oldTree k (.var 0) (.var 1) (dst k)
def child := Term.binary (Denial.compile k) (.var (n := 4) 0) (.var 1)

variable {v : Fin 4 → Term 2}

def apply {Y Z : Term 2} (ctx : Proof Γ (envOk W G)) (hv : ∀ j, Proof Γ (expression W (v j)))
    (pr : Row Γ W G (Pattern.form (direct v) (check k)))
    (hy : Proof Γ (expression W Y)) (hz : Proof Γ (expression W Z))
    {A : Formula 6} (p : Proof [] (.imp (input k) A)) :
    Row Γ W G (Pattern.form (direct (xs v Y Z)) A) := by
  have ok := directValid (xs := xs v Y Z)
    (Fin.cases (hv 0) (Fin.cases (hv 1) (Fin.cases (hv 2) (Fin.cases (hv 3)
      (Fin.cases hy (Fin.cases hz (fun j => Fin.elim0 j)))))))
  let r := Template.Standard.applyFixed ok (ClaimCode.Path.fromEnv ctx) p
  exact ⟨_,applyRow ctx (Pattern.formProof ok.valid A) r.check pr.check⟩


def widthRow (ctx : Proof Γ (envOk W G)) (hv : ∀ j, Proof Γ (expression W (v j)))
    (pr : Row Γ W G (Pattern.form (direct v) (check k))) :
    Row Γ W G (Pattern.form (direct v) (WidthScan.valid (tree k) .zero)) := by
  let r := apply k ctx hv pr (hv 0) (hv 1) (rootWidth k)
  cases k <;> exact r

def liveRow (ctx : Proof Γ (envOk W G)) (hv : ∀ j, Proof Γ (expression W (v j)))
    (pr : Row Γ W G (Pattern.form (direct v) (check k))) :
    Row Γ W G (live (Pattern.expr v (tree k))) := by
  let r := apply k ctx hv pr (hv 0) (hv 1) (rootLive k)
  cases k <;> exact r

def sameRow (ctx : Proof Γ (envOk W G)) (hv : ∀ j, Proof Γ (expression W (v j)))
    (pr : Row Γ W G (Pattern.form (direct v) (check k))) :
    Row Γ W G (context (Pattern.expr v (tree k)) (Pattern.expr v (dst k))) := by
  let r := apply k ctx hv pr (hv 0) (hv 1) (rootCtx k)
  cases k <;> exact r

def childRow (ctx : Proof Γ (envOk W G)) (hv : ∀ j, Proof Γ (expression W (v j)))
    (pr : Row Γ W G (Pattern.form (direct v) (check k))) :
    Row Γ W G (equals (left (Pattern.expr v (tree k))) (Pattern.expr v (child k))) := by
  let r := apply k ctx hv pr (hv 0) (hv 1) (rootChild k)
  cases k <;> exact r

end Old
end Safe
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
