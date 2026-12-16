import TimeTravelZF.TripAgreementProofTreePathRequests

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

def fillAt (r t : Term n) := Term.binary fillCode t r
def closeAt (d w t : Term n) := Term.binary Partial.closeCode t (pair d w)
def slots (i d w : Term n) := Term.binary protectSlot i (pair d w)

def replaceHit (x : Term n) (e : Proof Δ (.eq i d)) :
    Proof Δ (.eq (fillAt (pair d x) (tagTerm 1 i)) (tagTerm 0 x)) := by
  let ts : Fin 2 → Term n := Fin.cases i (Fin.cases (pair d x) Fin.elim0)
  have v : Proof Δ (.eq (.app (.proj 0) ts) d) := (.equation (.proj 0 ts) : Proof Δ (.eq _ i)).eqTrans e
  have r : Proof Δ (.eq (.app (.proj 1) ts) (pair d x)) := .equation (.proj 1 ts)
  exact (highEq keepValue replaceIndex _ _).eqTrans
    (Orient.selectYes (Orient.equalYes v ((unaryComp .leftCode _ ts r).eqTrans (pairFields.left _ _)))
      (fixedEq 0 ((unaryComp .rightCode _ ts r).eqTrans (pairFields.right _ _))))

def replaceMiss (x : Term n) (lt : Proof Δ (upper i d)) :
    Proof Δ (.eq (fillAt (pair d x) (tagTerm 1 i)) (tagTerm 1 i)) := by
  let ts : Fin 2 → Term n := Fin.cases i (Fin.cases (pair d x) Fin.elim0)
  have v : Proof Δ (.eq (.app (.proj 0) ts) i) := .equation (.proj 0 ts)
  have r : Proof Δ (.eq (.app (.proj 1) ts) (pair d x)) := .equation (.proj 1 ts)
  have ne : Proof Δ (Formula.eq i d).neg :=
    .impIntro (Occurrence.incompatible (replaceBound (Proof.symmEq (show Proof (Formula.eq i d :: Δ) (.eq i d) from assumeEq)) (.refl _) (withinSelf d))
      (PRA.under _ lt))
  exact (highEq keepValue replaceIndex _ _).eqTrans
    (Orient.selectNo (Orient.equalNo v ((unaryComp .leftCode _ ts r).eqTrans (pairFields.left _ _)) ne)
      (fixedEq 1 v))

def keep (r a : Term n) : Proof Δ (.eq (fillAt r (tagTerm 0 a)) (tagTerm 0 a)) := by
  let ts : Fin 2 → Term n := Fin.cases a (Fin.cases r Fin.elim0)
  exact (lowEq keepValue replaceIndex a r).eqTrans (fixedEq 0 (.equation (.proj 0 ts)))

def bound (w : Term n) (lt : Proof Δ (Internal.lower d (.unary .succ i))) :
    Proof Δ (.eq (slots i d w) (tagTerm 1 i)) := by
  let ts : Fin 2 → Term n := Fin.cases i (Fin.cases (pair d w) Fin.elim0)
  have v : Proof Δ (.eq (.app (.proj 0) ts) i) := .equation (.proj 0 ts)
  have r : Proof Δ (.eq (.app (.proj 1) ts) (pair d w)) := .equation (.proj 1 ts)
  have l := (unaryComp .leftCode _ ts r).eqTrans (pairFields.left _ _)
  exact takeSucc _ _ _ ts ((binaryComp .sub _ _ ts l v).eqTrans
    (.impElim (zeroCases _) (diffLive lt))) (fixedEq 1 v)

def free (w : Term n) (hi : Proof Δ (Internal.lower i d)) :
    Proof Δ (.eq (slots i d w) (tagTerm 0 (Env.get w (Occurrence.index i d)))) := by
  let ts : Fin 2 → Term n := Fin.cases i (Fin.cases (pair d w) Fin.elim0)
  have v : Proof Δ (.eq (.app (.proj 0) ts) i) := .equation (.proj 0 ts)
  have r : Proof Δ (.eq (.app (.proj 1) ts) (pair d w)) := .equation (.proj 1 ts)
  have l := (unaryComp .leftCode _ ts r).eqTrans (pairFields.left _ _)
  have b := (unaryComp .rightCode _ ts r).eqTrans (pairFields.right _ _)
  exact takeZero _ _ _ ts ((binaryComp .sub _ _ ts l v).eqTrans (Commute.boundZero hi))
    (fixedEq 0 (binaryComp getDefault _ _ ts b (binaryComp .sub _ _ ts v l)))

def slot (i d w x : Term n) :
    Proof Δ (.eq (fillAt (pair d x) (slots i (.unary .succ d) w))
      (slots i d (push x w))) := by
  refine casesOf (P := Internal.lower i d) (Q := upper i d) (Internal.compare i d) ?_ ?_
  · have ge : Proof (Internal.lower i d :: Δ) (Internal.lower i d) := assumeEq
    refine Proof.eqTrans ?_ (free _ ge).symmEq
    refine casesOf (P := Internal.lower i (.unary .succ d)) (Q := upper i (.unary .succ d))
      (Internal.compare _ _) ?_ ?_
    · have hi : Proof (Internal.lower i (.unary .succ d) :: Internal.lower i d :: Δ)
          (Internal.lower i (.unary .succ d)) := assumeEq
      exact (mapTwo fillCode (free w hi) (.refl _)).eqTrans
        ((keep _ _).eqTrans (mapTwo .nodeCode (.refl _) (Occurrence.older x w hi)))
    · have lt : Proof (upper i (.unary .succ d) :: Internal.lower i d :: Δ)
          (upper i (.unary .succ d)) := assumeEq
      have le := PairRange.strictBound lt
      have eq := PairRange.antisymm (PRA.under _ ge) (Inst.strip le)
      exact (mapTwo fillCode (bound w le) (.refl _)).eqTrans
        ((replaceHit x eq).eqTrans (mapTwo .nodeCode (.refl _) (Occurrence.newest x w eq)))
  · have lt : Proof (upper i d :: Δ) (upper i d) := assumeEq
    have le := PairRange.strictBound lt
    exact (mapTwo fillCode (bound w (withinPrev (incBound le))) (.refl _)).eqTrans
      ((replaceMiss x lt).eqTrans (bound _ le).symmEq)
end Fusion

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
