import TimeTravelZF.CertificateSessionMinimumContextTableRawStockCalculationSound
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.Joint.Stock.RawLeaf
open Program PRLogic PRA Scan
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Script.Scan TreeScan Lowering TreeScan.Library
open TreeScan.Travel TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement.ProofTree.Depth
variable {n : Nat} {Δ : List (Formula n)} {x y z w a b d g : Term n}
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
set_option pp.maxSteps 130
attribute [local irreducible] Arithmetic.Certificate.program
attribute [local irreducible] TreeScan.scan


namespace Receipt
open Calculation (inc nil valid)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PhysicalLaunch
variable {p q l r u v c t : Term n}

inductive Kind where
  | compute | row | nonzero

def start (j : Kind) (x : Term n) :=
  match j with
  | .nonzero => inc (MatrixDispatch.Kind.arg x)
  | _ => MatrixDispatch.Kind.left x
def finish (j : Kind) (x : Term n) :=
  match j with
  | .nonzero => Calculation.nil
  | .compute => MatrixDispatch.Kind.right .compute x
  | .row => MatrixDispatch.Kind.right .row x

def matchesNode (j : Kind) (e x : Term n) :=
  Formula.conj (Calculation.valid e) (.conj (.eq (ctx e) (ctx x))
    (.conj (.eq (TreeScan.shape e) (start j x)) (.eq (instr e) (finish j x))))

theorem free (j : Kind) (e x : Term n) : QuantifierFree (matchesNode j e x) :=
  .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))

def fail (j : Kind) := Test.code (matchesNode j (.var (n := 2) 0) (.var 1)).neg

theorem failSub (j : Kind) (e x : Term n) :
    (matchesNode j (.var 0) (.var 1)).neg.subst (slots e x) = (matchesNode j e x).neg := by
  cases j <;> simp only [matchesNode,Calculation.valid,Calculation.run,start,finish,TreeScan.shape,instr,
    TreeScan.fields,ctx,hd,tl,MatrixDispatch.Kind.left,MatrixDispatch.Kind.right,MatrixDispatch.Kind.arg,
    fst,snd,inc,Calculation.nil,tagTerm,Formula.neg,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst_one,Pattern.substNum,Term.subst] <;> rfl

def reflect (j : Kind) (e x : Term n) :
    Test.Reflects (slots e x) (fail j) (matchesNode j e x).neg := by
  have h := Test.correct (slots e x) (.imp (free j (.var 0) (.var 1)) .falsum)
  rw [show Formula.imp (matchesNode j (.var (n := 2) 0) (.var 1)) .falsum =
    (matchesNode j (.var 0) (.var 1)).neg from rfl, failSub] at h
  exact h

/-- The bound is supplied independently of the proof. A producer must still
    certify that its chosen encoding lies below the bound. -/
def found (j : Kind) (bound x : Term n) :=
  (Inputs.passes (fail j) (.unary .succ bound) x).neg
def selected (j : Kind) (bound x : Term n) :=
  Inputs.witness (fail j) (.unary .succ bound) x

def introduce {j : Kind} (proof : Proof Δ (matchesNode j a x))
    (limit : Proof Δ (Internal.lower b a)) : Proof Δ (found j b x) := by
  refine .impIntro ?_
  have h : Proof (Inputs.passes (fail j) (.unary .succ b) x :: Δ)
      (Inputs.ok (fail j) a x) := Inputs.read assumeEq (incBound (PRA.under _ limit))
  exact ((reflect j a x).take h).impElim (PRA.under _ proof)

def recover {j : Kind} (h : Proof Δ (found j b x)) :
    Proof Δ (matchesNode j (selected j b x) x) := by
  have no := ((Inputs.detect (fail j) (.unary .succ b) x).impElim h).conjRight
  refine .impElim (.peirce (B := .falsum)) (.impIntro (.absurd ?_))
  exact (PRA.under _ no).impElim ((reflect j _ x).give (.logical (.premise .zero)))

def equality {j : Kind} (h : Proof Δ (found j b x)) (v : Proof Δ (Truth.checked w (ctx x) p q)) :
    Proof Δ (Calculation.fact w (start j x) (finish j x)) := by
  have a := recover h
  have e := Calculation.sound a.conjLeft (Inputs.Archive.Links.Cert.Vault.Rows.rewrite
    a.conjRight.conjLeft.symmEq (.refl _) (.refl _) v)
  exact Calculation.change (.conjIntro a.conjRight.conjRight.conjLeft.symmEq
    a.conjRight.conjRight.conjRight.symmEq) e

def impossible (h : Proof Δ (found .nonzero b x)) (v : Proof Δ (Truth.checked w (ctx x) p q)) :
    Proof Δ .falsum :=
  .impElim (.succNotZero _) ((Eval.succEq _ _).symmEq.eqTrans
    ((equality h v).eqTrans (Eval.zeroEq _ _)))

def enlarge : Program 1 := nodeCode.apply₂ (.proj 0) (.proj 0)
def limit : Nat → Program 1
  | 0 => .proj 0
  | i+1 => enlarge.apply₁ (limit i)

/-- This default is a parameter choice only, with no completeness assertion. -/
def standard := limit 128

end Receipt
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.Joint.Stock.RawLeaf
