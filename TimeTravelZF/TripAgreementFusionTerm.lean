import TimeTravelZF.TripAgreementFusionCases

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Fusion
open Library Library.Partial Lowering
open Inputs
open Inputs.Archive.Links.Cert.Vault.Dynamic (Across two)
variable {ys zs : Fin 3 → Term n} {P Q : Program 3}

def schema : Formula 2 :=
  claim (.var 0) (fst (.var 1)) (fst (snd (.var 1))) (snd (snd (.var 1)))
theorem plain : QuantifierFree schema := .eq _ _
theorem inst (f z : Term n) : schema.subst (Fin.cases f (Fin.cases z Fin.elim0)) =
    claim f (fst z) (fst (snd z)) (snd (snd z)) := by
  simp only [schema,claim,fillAt,closeAt,pair,push,fst,snd,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst,Fin.cases_zero]
  rfl

def test := Test.code schema
def below (z f : Term n) := Inputs.passes test f z

def earlier (ih : Proof Δ (below z f)) (lt : Proof Δ (Internal.lower f (.unary .succ a))) :
    Proof Δ (claim a (fst z) (fst (snd z)) (snd (snd z))) := by
  rw [← inst]
  exact (Test.correct _ plain).take (Inputs.read ih lt)

def children (ih : Proof Δ (claim a d w x))
    (A : Proof Δ (.eq (.app P (env f (src d w))) a))
    (B : Proof Δ (.eq (.app P (env f (dst d w x))) a))
    (lt : Proof Δ (Internal.lower f (.unary .succ a))) :
    Rel Δ (pair d x) (env f (src d w)) (env f (dst d w x))
      (readTable.apply₃ (.proj 0) (.proj 1) P) :=
  (mapTwo fillCode (Partial.get A lt) (.refl _)).eqTrans
    (ih.eqTrans (Partial.get B lt).symmEq)

def nonempty (ih : Proof Δ (below z (node k a b))) :
    Proof Δ (claim (node k a b) (fst z) (fst (snd z)) (snd (snd z))) := by
  let f := node k a b
  let d := fst z
  let w := fst (snd z)
  let x := snd (snd z)
  let L := env f (src d w)
  let B := env f (dst d w x)
  have e := Partial.first (Δ := Δ) protectSlot zeroSlot f (src d w)
  have h := Partial.first (Δ := Δ) protectSlot zeroSlot f (dst d w x)
  have tag := (firstEq e).eqTrans (firstEq h).symmEq
  have l := (moreEq e).eqTrans (tailEq _ _)
  have r := (moreEq h).eqTrans (tailEq _ _)
  have body := children (earlier ih (bodySmaller _ _)) l r (bodySmaller _ _)
  have left := children (earlier ih (leftSmaller _ _ _))
    ((unaryComp .leftCode _ L l).eqTrans (pairFields.left _ _))
    ((unaryComp .leftCode _ B r).eqTrans (pairFields.left _ _)) (leftSmaller _ _ _)
  have right := children (earlier ih (rightSmaller _ _ _))
    ((unaryComp .rightCode _ L l).eqTrans (pairFields.right _ _))
    ((unaryComp .rightCode _ B r).eqTrans (pairFields.right _ _)) (rightSmaller _ _ _)
  exact finish (branch 1 tag (low f d w x) (branch 2 tag (high L B _) (branch 3 tag
    (incRel body) (branch 4 tag (binRel false left right) (binRel true left right)))))

def recode (eq : Proof Δ (.eq f g)) (ok : Proof Δ (claim g d w x)) : Proof Δ (claim f d w x) :=
  (mapTwo fillCode (mapTwo Partial.closeCode eq (.refl _)) (.refl _)).eqTrans
    (ok.eqTrans (mapTwo Partial.closeCode eq.symmEq (.refl _)))

def establish (ih : Proof Δ (below z f)) :
    Proof Δ (claim f (fst z) (fst (snd z)) (snd (snd z))) := by
  refine casesOf (P := .eq f .zero) (Q := nonzeroTerm f) (.impIntro (.logical (.premise .zero))) ?_ ?_
  · exact recode assumeEq (empty _ _ _)
  · have live : Proof (nonzeroTerm f :: Δ) (nonzeroTerm f) := .logical (.premise .zero)
    have e := (PairRange.nonempty live).symmEq.eqTrans
      (mapTwo .nodeCode (.refl _) (PairRange.allPairs _).symmEq)
    exact recode e (nonempty ((mapTwo (Inputs.check test) e.symmEq (.refl _)).eqTrans (PRA.under _ ih)))

def advance (ih : Proof Δ (below z i)) : Proof Δ (below z (.unary .succ i)) := by
  have h := establish ih
  rw [← inst] at h
  exact (Inputs.yes ((Test.correct _ plain).give h)).eqTrans ih

def all (z i : Term n) : Proof Δ (below z i) := by
  let A := Inputs.passes test (.var 0) (rise z)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty test z
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance (z := rise z) (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

/-- Close under one more binder and then open it at x. This equals
closing in the extended environment, for arbitrary arithmetic codes. -/
def term (f d w x : Term n) : Proof Δ (claim f d w x) := by
  have h := establish (all (Δ := Δ) (pair d (pair w x)) f)
  have D := pairFields.left (Γ := Δ) d (pair w x)
  have B := pairFields.right (Γ := Δ) d (pair w x)
  have W := Annotation.head B
  have X := Annotation.tail B
  have srcEq := mapTwo .pairCode (mapOne .succ D) W
  have dstEq := mapTwo .pairCode D (mapTwo .nodeCode X W)
  exact (mapTwo fillCode (mapTwo Partial.closeCode (.refl _) srcEq.symmEq)
    (mapTwo .pairCode D.symmEq X.symmEq)).eqTrans
    (h.eqTrans (mapTwo Partial.closeCode (.refl _) dstEq))
end Fusion

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
