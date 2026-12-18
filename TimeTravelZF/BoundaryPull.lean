import TimeTravelZF.BoundaryCoverageRules
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Coverage
open Travel Travel.Inputs Travel.Inputs.Archive Travel.Agreement.ProofTree.Depth
variable {z d u v w m r l g : Term n}

def preimageLaw : Law where
  claim g k y := .imp (mem (shift g k) y)
    (.conj (Internal.lower y k) (mem g (.binary .sub y k)))
  free _ _ _ := .imp (.eq _ _) (.conj (.eq _ _) (.eq _ _))
  subst := by
    intros
    simp only [shift,mem,Internal.lower,Formula.subst,Term.subst_binary,Term.subst_one]

def preimageRules : preimageLaw.Rules where
  nil := by
    intro n Γ k y
    exact .impIntro (.absurd (.impElim (Grid.nilFalse y)
      (Grid.changeMem (shiftNil k).symmEq assumeEq)))
  cons := by
    intro n Γ x g k y ih
    let P := mem (shift (Source.cell x g) k) y
    have hit := Grid.changeMem (Δ := P :: Γ) (a := y) (shiftCons x g k).symmEq assumeEq
    refine .impIntro (Grid.splitMem hit (.impIntro ?_) (.impIntro ?_))
    · have e : Proof (.eq (plus k x) y :: P :: Γ) (.eq (plus k x) y) := assumeEq
      have diff := (mapTwo .sub e.symmEq (.refl k)).eqTrans (cancelFirst k x)
      exact .conjIntro (fitOfGap e) ((mapTwo Lists.member (.refl _) diff).eqTrans (memHead _ _))
    · have h := Proof.impElim (PRA.under (mem (shift g k) y) (PRA.under P ih)) assumeEq
      exact .conjIntro (.conjLeft h) (memTail x (.conjRight h))

def preimage (h : Proof Δ (mem (shift g k) y)) :
    Proof Δ (Internal.lower y k) × Proof Δ (mem g (.binary .sub y k)) := by
  have p := Proof.impElim (preimageLaw.prove preimageRules g k y) h
  exact ⟨.conjLeft p,.conjRight p⟩

def pullLaw : Law where
  claim g d k := .imp (Travel.sub (shift g k) (shift d k)) (Travel.sub g d)
  free _ _ _ := .imp (.eq _ _) (.eq _ _)
  subst := by
    intros
    simp only [shift,Travel.sub,Formula.subst,Term.subst_binary,Term.subst_one]

def pullRules : pullLaw.Rules where
  nil _ _ := .impIntro (subNil _)
  cons := by
    intro n Γ x g d k ih
    let P := Travel.sub (shift (Source.cell x g) k) (shift d k)
    have e := mapTwo Lists.included (shiftCons (Δ := P :: Γ) x g k).symmEq (.refl (shift d k))
    have h := uncons (e.eqTrans assumeEq)
    have mem' := (preimage (.conjLeft h)).2
    have key := (mapTwo Lists.member (.refl d) (cancelFirst k x).symmEq).eqTrans mem'
    exact .impIntro (subCons key (.impElim (PRA.under P ih) (.conjRight h)))

def pullSet (h : Proof Δ (.eq (.binary Lists.sameSet (shift g k) (shift d k)) .one)) :
    Proof Δ (.eq (.binary Lists.sameSet g d) .one) := by
  have r := Journey.inclusions h
  exact sameSet (.impElim (pullLaw.prove pullRules g d k) r.1)
    (.impElim (pullLaw.prove pullRules d g k) r.2)

def companionOf (roof : Proof Δ (.eq (fst b) .one))
    (eq : Proof Δ (.eq (.binary Lists.sameSet (Travel.history b)
      (Source.cell x (Travel.history a))) .one)) : Proof Δ (companion x a b) := by
  let ys := input x a b
  have arg : Proof Δ (.eq (.app (.proj 0) ys) x) := .equation (.proj 0 ys)
  have key : Proof Δ (.eq (.app (.proj 1) ys) a) := .equation (.proj 1 ys)
  have mark : Proof Δ (.eq (.app (.proj 2) ys) b) := .equation (.proj 2 ys)
  have top := (unaryComp .leftCode _ ys mark).eqTrans roof
  have prev := unaryComp .rightCode _ ys (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys key))
  have next := unaryComp .rightCode _ ys (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys mark))
  exact Orient.selectYes (v := .zero 3) top
    ((binaryComp Lists.sameSet _ _ ys next (binaryComp .nodeCode _ _ ys arg prev)).eqTrans eq)

def pull (h : Proof Δ (companion (plus k x) (Travel.copy a k c) (Travel.copy b k c))) :
    Proof Δ (companion x a b) := by
  have key := carried (Δ := Δ) a k c
  have mark := carried (Δ := Δ) b k c
  have r := Journey.marker h
  have e := (shiftCons x (Travel.history a) k).eqTrans
    (mapTwo .nodeCode (.refl _) key.hist.symmEq)
  exact companionOf (mark.flag.symmEq.eqTrans r.1)
    (pullSet ((mapTwo Lists.sameSet mark.hist.symmEq e).eqTrans r.2))
end Coverage

end TimeTravelZF.Inaccessible.Deduction.Sequence
