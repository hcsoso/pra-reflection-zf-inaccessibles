import TimeTravelZF.TripAgreementJointMask

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Joint
def maskPush (a x : Term n) : Proof Δ (.eq (mask (push a x)) (push .one (mask x))) :=
  (mappedCons (.proj 1) a x .one).eqTrans (mapTwo .nodeCode (.equation (.proj 1 _)) (.refl _))

def maskLaw : Law where
  claim x k _ := .eq (mask (shift x k)) (mask x)
  free _ _ _ := .eq _ _
  subst := by intros; simp only [mask,mapped,shift,Formula.subst,Term.subst_binary,Term.subst_one]

def maskRules : maskLaw.Rules where
  nil := by
    intro m Γ k _
    exact mapTwo (Lists.transform (.proj 1)) (shiftNil k) (.refl _)
  cons := by
    intro m Γ a x k _ ih
    exact (mapTwo (Lists.transform (.proj 1)) (shiftCons a x k) (.refl .one)).eqTrans
      ((maskPush _ _).eqTrans ((mapTwo .nodeCode (.refl _) ih).eqTrans (maskPush _ _).symmEq))

def maskShift (x k : Term n) : Proof Δ (.eq (mask (shift x k)) (mask x)) :=
  maskLaw.prove maskRules x k .zero

def shiftScope (k : Term n) (h : Proof Δ (inScope f g x y)) :
    Proof Δ (inScope f g (shift x k) (shift y k)) :=
  Pass.bindings (maskShift _ _) (maskShift _ _) h

def openScope (a b : Term n) (h : Proof Δ (inScope (tagTerm 10 f) (tagTerm 10 g) x y)) :
    Proof Δ (inScope f g (push a x) (push b y)) :=
  Pass.bindings (maskPush _ _) (maskPush _ _) (Pass.underObject h probeOne)

def scopedPair (tag : Nat) (lt : tag < 3) (L : Proof Δ (inRange x a)) (R : Proof Δ (inRange x b))
    (M : Proof Δ (inRange y c)) (N : Proof Δ (inRange y d)) :
    Proof Δ (inScope (joinCode tag a b) (joinCode tag c d) x y) :=
  pairIntro tag lt (Occurrence.transport (marked L).symmEq (marked M).symmEq probeOne)
    (Occurrence.transport (marked R).symmEq (marked N).symmEq probeOne)

def rejectMissing (i j : Term n) :
    Proof Δ (inScope (joinCode 1 i j) (joinCode 1 i j) .zero (push .zero .zero)).neg := by
  refine .impIntro ?_
  have h := pairElim (s := probe) (x := mask .zero) (y := mask (push .zero .zero))
    (a := i) (b := j) (c := i) (d := j) (Δ := inScope (joinCode 1 i j) (joinCode 1 i j)
      .zero (push .zero .zero) :: Δ) 1 (by decide) (.logical (.premise .zero))
  have bad := present (Proof.conjLeft (forced (.conjLeft h)))
  exact .impElim (.succNotZero i) (endFit (replaceBound sizeNil (.refl _) bad))
end Joint
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
