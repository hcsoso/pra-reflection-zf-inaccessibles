import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineMove
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open ClaimCode.Path.ArithmeticRead (direct directValid)
open TreeScan.Travel.Agreement
open Script.Scan (nonzeroTerm liveEq)
open Template (Row pairMove)
open Transfer Aux Aux.Replay
open Safe
open ScannerCode (fixedP)
open RootCut (four)
set_option maxRecDepth 9000
set_option maxHeartbeats 90000
set_option pp.maxSteps 120
namespace Layers
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open TreeScan Lowering
variable {n : Nat} {v : Fin n → Term 2}
variable (ctx : Proof Γ (envOk W G)) (u : Proof Γ (symbolOk (.numeral 3) U))
variable (valid : ∀ i, Proof Γ (expression W (v i)))
def readAt (U : Term 2) (v : Fin n → Term 2) (a b : Term n) :=
  reads (ScannerCode.scanner U) (Pattern.expr v a) (Pattern.expr v b)

theorem onFour (v : Fin n → Term 2) (a b c d : Term n) (x : Term 4) :
    Pattern.expr (four (Pattern.expr v a) (Pattern.expr v b) (Pattern.expr v c) (Pattern.expr v d)) x =
      Pattern.expr v (x.subst (four a b c d)) := by
  rw [plugged]
  congr 1
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)))) i <;> rfl

theorem onTwo (v : Fin n → Term 2) (a b : Term n) (x : Term 2) :
    Pattern.expr (Scan.slots (Pattern.expr v a) (Pattern.expr v b)) x =
      Pattern.expr v (x.subst (Scan.slots a b)) := by
  rw [plugged]
  congr 1
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)) i <;> rfl

theorem fixedEq (v : Fin n → Term 2) (a b : Term n) :
    Rise.fixedRead (Pattern.expr v a) (Pattern.expr v b) =
      Pattern.form (direct v) (provesAt Rise.emptyScanner a b) := by
  let f := TreeScan.checkAt Rise.emptyScanner
  change equals (Pattern.expr (Scan.slots (Pattern.expr v a) (Pattern.expr v b))
    (.binary f (.var 0) (.var 1)))
    (Pattern.expr (Scan.slots (Pattern.expr v a) (Pattern.expr v b)) .one) = _
  rw [onTwo,onTwo,Term.subst_binary,Term.subst_one]
  rfl

include ctx u valid in
def fixed (a b : Term n) (p : Proof [] (provesAt Rise.emptyScanner a b)) :
    Row Γ W G (readAt U v a b) := by
  let r := Template.Standard.applyFixed (directValid valid) (ClaimCode.Path.fromEnv ctx) p
  exact Rise.move ctx u (Pattern.exprProof v valid a) (Pattern.exprProof v valid b)
    ((congrArg (Row Γ W G) (fixedEq v a b)).mpr r)

include ctx u valid in
def cut (a b l r : Term n) (left : Row Γ W G (readAt U v l (push a b)))
    (right : Row Γ W G (readAt U v r (deniedCtx a b))) :
    Row Γ W G (readAt U v (cutCell a b l r) b) := by
  let σ := four (Pattern.expr v a) (Pattern.expr v b) (Pattern.expr v l) (Pattern.expr v r)
  let τ := four a b l r
  have ok := fourOk (Pattern.exprProof v valid a) (Pattern.exprProof v valid b)
    (Pattern.exprProof v valid l) (Pattern.exprProof v valid r)
  have el : Cut.leftCtx.subst τ = push a b := by rw [Cut.leftCtx,push,Term.subst_binary]; rfl
  have er : Cut.rightCtx.subst τ = deniedCtx a b := by
    simp only [Cut.rightCtx,deniedCtx,push,tagTerm,Term.subst_binary,Pattern.substNum]
    rfl
  have ec : Cut.staticCell.subst τ = cutCell a b l r := by
    simp only [Cut.staticCell,cutCell,Stock.cellTerm,tagTerm,Term.subst_binary,Pattern.substNum]
    rfl
  have y : Row Γ W G (reads (ScannerCode.scanner U) (σ 2) (Pattern.expr σ Cut.leftCtx)) := by
    unfold σ
    rw [onFour,el]
    exact left
  have z : Row Γ W G (reads (ScannerCode.scanner U) (σ 3) (Pattern.expr σ Cut.rightCtx)) := by
    unfold σ
    rw [onFour,er]
    exact right
  let p := Cut.finish ctx u ok y z
  rw [onFour,ec] at p
  exact p

include ctx u valid in
def change (a b g : Term n) (eq : Proof [] (.eq a b)) (h : Row Γ W G (readAt U v b g)) :
    Row Γ W G (readAt U v a g) := by
  let hg := Pattern.exprProof v valid g
  let e := Template.Standard.applyFixed (directValid valid) (ClaimCode.Path.fromEnv ctx) eq
  let r : Row Γ W G (equals (Pattern.expr v g) (Pattern.expr v g)) := ⟨_,reflRow ctx hg⟩
  exact Initial.moveRead ctx (SeedSymbols.scanner u) (Pattern.exprProof v valid a)
    (Pattern.exprProof v valid b) hg hg e r h

end Layers
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
