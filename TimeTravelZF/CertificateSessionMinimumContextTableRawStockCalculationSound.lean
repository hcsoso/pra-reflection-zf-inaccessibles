import TimeTravelZF.CertificateSessionMinimumContextTableRawStockCalculationSteps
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


namespace Calculation
open Number (val)
variable {p q l r u v c t : Term n}

def good (x z : Term n) :=
  Truth.checked (fst z) (ctx x) (fst (snd z)) (snd (snd z))

def law (x z : Term n) :=
  Formula.imp (valid x) (.imp (good x z) (solved (fst z) x))

def code := Descent.normalize (Test.code (law (.var 0) (.var 1)))

theorem lawSub (x z : Term n) :
    (law (.var 0) (.var 1)).subst (slots x z) = law x z := by
  simp only [law,valid,good,solved,run,fact,Number.val,Eval.atCode,Env.nums,Truth.checked,
    Inputs.aligned,Travel.size,Inputs.passes,Inputs.bad,Inputs.bundle,pair,TreeScan.shape,ctx,
    instr,TreeScan.fields,hd,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_one,Term.subst_zero,Term.subst]
  rfl

theorem lawFree (x z : Term n) : QuantifierFree (law x z) :=
  .imp (.eq _ _) (.imp (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))) (.eq _ _))

def give (h : Proof Δ (law x z)) : Proof Δ (Prefix.holds code x z) := by
  rw [← lawSub] at h
  exact Descent.give ((Test.correct _ (lawFree _ _)).give h)
def take (h : Proof Δ (Prefix.holds code x z)) : Proof Δ (law x z) := by
  rw [← lawSub]
  exact (Test.correct _ (lawFree _ _)).take (Descent.take h)

def descend (prev : Proof Δ (Prefix.below code x z)) (v : Proof Δ (good x z))
    (lt : Proof Δ (Internal.lower x (.unary .succ y))) :
    Proof Δ (.imp (.conj (valid y) (.eq (ctx y) (ctx x))) (solved (fst z) y)) := by
  let H := Formula.conj (valid y) (.eq (ctx y) (ctx x))
  have e : Proof (H :: Δ) H := .logical (.premise .zero)
  have t := PRA.under H (take (Prefix.get code prev lt))
  exact .impIntro ((t.impElim e.conjLeft).impElim
    (Inputs.Archive.Links.Cert.Vault.Rows.rewrite e.conjRight.symmEq (.refl _) (.refl _) (PRA.under H v)))

def step : Prefix.Step code := by
  intro n Γ x z p
  let Ψ := good x z :: valid x :: Γ
  have yes : Proof Ψ (valid x) := .logical (.premise (.succ .zero))
  have v : Proof Ψ (good x z) := .logical (.premise .zero)
  have e := TreeScan.rebuild (TreeScan.liveOf (rule := rule) yes)
  have prev := PRA.under (good x z) (PRA.under (valid x) p)
  have l := descend prev v (replaceBound e (.refl _) (leftSmaller _ _ _))
  have r := descend prev v (replaceBound e (.refl _) (rightSmaller _ _ _))
  refine give (.impIntro (.impIntro (casesOfRules options ?_ (inspect yes))))
  intro j
  exact .impIntro (solve j (PRA.under _ v) (PRA.under _ l) (PRA.under _ r) (.logical (.premise .zero)))

def sound (yes : Proof Δ (valid x)) (h : Proof Δ (Truth.checked w (ctx x) u v)) :
    Proof Δ (solved w x) := by
  let z := pair w (pair u v)
  have e := pairFields.right (Γ := Δ) w (pair u v)
  have a : Proof Δ (.eq (fst (snd z)) u) := (mapOne .leftCode e).eqTrans (pairFields.left _ _)
  have b : Proof Δ (.eq (snd (snd z)) v) := (mapOne .rightCode e).eqTrans (pairFields.right _ _)
  have c := pairFields.left (Γ := Δ) w (pair u v)
  have goodZ : Proof Δ (good x z) := Truth.move (mapOne .rightCode (mapOne _ c.symmEq))
    (Inputs.Archive.Links.Cert.Vault.Rows.rewrite (.refl _) a.symmEq b.symmEq h)
  have proof := ((take (Prefix.run code step x z)).impElim yes).impElim goodZ
  have f : Proof Δ (.eq (Env.nums (fst z)) (Env.nums w)) := mapOne .rightCode (mapOne _ c)
  exact (mapTwo numberValue (.refl _) f.symmEq).eqTrans
    (proof.eqTrans (mapTwo numberValue (.refl _) f))

end Calculation
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.Joint.Stock.RawLeaf
