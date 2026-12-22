import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterGrow
import TimeTravelZF.CertificateSessionMinimumSeedScannerEither
import TimeTravelZF.CertificateSessionMinimumSeedSwitchLoop
import TimeTravelZF.CertificateSessionMinimumSeedScannerGenerator
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel.Agreement hiding project
open Uniform.Fields.SeedScanner
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open MinimumFold.Pack (Expressible)
open MinimumFold.Pack.ContextCode
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130
open TreeScan.Travel (size cat catNil)
open CompileTerm.Checked.Cursor (post state subState preNil atTail atHead splitPost atEnd)
variable {i t : Term n}
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {e p q r u v : Term n}
open TreeScan.Travel (fst snd pair)
open MinimumFold.Pack (bind)
open PathFold.Packed
open Loop (X I)
open TreeScan.Travel.Inputs
open TreeScan.Travel (Law catCons)
open Scan.MP
open Stopping

namespace Route
open Lowering (tagP bodyP)
def paths (t : Term n) := Term.unary PathCode.scan t

def numeralApart (a b : Nat) (h : a ≠ b) :
    Proof Δ (Formula.eq (Term.numeral a) (.numeral b)).neg := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => contradiction
    | succ b => exact .impIntro ((Proof.succNotZero _).impElim (Proof.symmEq (.logical (.premise .zero))))
  | succ a ih =>
    cases b with
    | zero => exact .succNotZero _
    | succ b =>
      have ne := ih b (by omega)
      refine .impIntro ((PRA.under _ ne).impElim ?_)
      exact (predSucc _).symmEq.eqTrans ((mapOne .pred (.logical (.premise .zero))).eqTrans (predSucc _))

def select {σ : Fin 2 → Term n} {a b c : Program 2} {j : Nat}
    (k : Nat) (h : Proof Δ (.eq (.app a σ) (.numeral j)))
    (l : Proof Δ (.eq (.app b σ) p)) (r : Proof Δ (.eq (.app c σ) q)) :
    Proof Δ (.eq (.app (ifOne (equalP a (constNat 2 k)) b c) σ) (if j = k then p else q)) := by
  by_cases e : j = k
  · subst j
    rw [ite_eq_left rfl]
    exact Orient.selectYes (Orient.equalYes h (constantAt _ _)) l
  · rw [ite_eq_right e]
    exact Orient.selectNo (Orient.equalNo h (constantAt _ _) (numeralApart _ _ e)) r

def kids (j : Nat) (l r : Term n) :=
  let a := add false (paths l)
  let b := add true (paths r)
  if j = 2 then cat a b else if j = 1 then a else if j = 3 then a else if j = 6 then a
    else if j = 8 then a else .zero

def cell (j : Nat) (s a g l r : Term n) := Stock.cellTerm s (cons (.numeral j) a) g l r

def tagAt {a : Program 2} {σ : Fin 2 → Term n} (h : Proof Δ (.eq (.app a σ) (cons p q))) :
    Proof Δ (.eq (.app (tagP a) σ) p) :=
  (unaryComp .leftCode _ σ ((unaryComp .pred _ σ h).eqTrans
    ((mapOne .pred (nodeEq _ _)).eqTrans (predSucc _)))).eqTrans (pairFields.left p q)

def bodyAt {a : Program 2} {σ : Fin 2 → Term n} (h : Proof Δ (.eq (.app a σ) (cons p q))) :
    Proof Δ (.eq (.app (bodyP a) σ) q) :=
  (unaryComp .rightCode _ σ ((unaryComp .pred _ σ h).eqTrans
    ((mapOne .pred (nodeEq _ _)).eqTrans (predSucc _)))).eqTrans (pairFields.right p q)

def scanEq (j : Nat) (s a g l r : Term n) :
    Proof Δ (.eq (paths (cell j s a g l r)) (cons .zero (kids j l r))) := by
  let f := PathCode.step
  let t := cell j s a g l r
  let u := cons (.numeral (n := n) j) a
  let z := pair s (pair u g)
  let σ := slots t (.unary (Program.table f) t)
  have x : Proof Δ (.eq (.app (.proj 0) σ) t) := .equation (.proj 0 σ)
  have h := tagAt (p := z) (q := pair l r) x
  have b := bodyAt (p := z) (q := pair l r) x
  have op := (unaryComp .leftCode _ σ ((unaryComp .rightCode _ σ h).eqTrans
    (pairFields.right s (pair u g)))).eqTrans (pairFields.left u g)
  have tag := tagAt (p := .numeral j) (q := a) op
  have left := (unaryComp .leftCode _ σ b).eqTrans (pairFields.left l r)
  have right := (unaryComp .rightCode _ σ b).eqTrans (pairFields.right l r)
  have prev := (ternaryComp .readTable _ (.proj 1) _ σ x (.equation (.proj 1 σ)) left).eqTrans
    (leftRead f z l r)
  have other := (ternaryComp .readTable _ (.proj 1) _ σ x (.equation (.proj 1 σ)) right).eqTrans
    (rightRead f z l r)
  have A := binaryComp (PathCode.extend false) _ (.zero 2) σ prev (.equation (.zero σ))
  have B := binaryComp (PathCode.extend true) _ (.zero 2) σ other (.equation (.zero σ))
  have both := binaryComp Lists.append _ _ σ A B
  exact (Unary.courseEq f t).eqTrans (binaryComp .nodeCode _ _ σ (.equation (.zero σ))
    (select 2 tag both (select 1 tag A (select 3 tag A (select 6 tag A
      (select 8 tag A (.equation (.zero σ))))))))

end Route
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer