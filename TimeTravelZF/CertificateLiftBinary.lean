import TimeTravelZF.CertificateLiftSentence

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Lifting
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth room normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}

def ltL (i x y : Term n) : Proof Δ (lower (cons i (cons x y)) (.unary .succ x)) :=
  TreeScan.extendBound (withinPrev (rightBound i (cons x y))) (leftBound x y)

def ltR (i x y : Term n) : Proof Δ (lower (cons i (cons x y)) (.unary .succ y)) :=
  TreeScan.extendBound (withinPrev (rightBound i (cons x y))) (rightBound x y)

def node0 (m d x : Term n) : Case m d (cons .zero x) formClaim := by
  intro Γ _
  let z := cons .zero x
  let w := room m d
  let H := well w z
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  have e := (gateElim (MP.right (sourceAt Sentence.step z w))
    (Proof.equation (.zero (env Sentence.step z w))) (open0 ok)).conjLeft
  exact .impIntro (Translation.moveWell
    ((mapTwo Shift.form (mapTwo .nodeCode (.refl .zero) e) (.refl d)).eqTrans
      (Walk.Action.falsum .shift d)) (bottomOk _))

def split1 (m d x y : Term n) : Case m d (cons (.numeral 1) (cons x y)) formClaim := by
  intro Γ ih
  let i : Term n := .numeral 1
  let z := cons i (cons x y)
  let w := room m d
  let H := well w z
  let xs := env Sentence.step z w
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  have p := MP.right (sourceAt (Δ := H :: Γ) Sentence.step z w)
  have q := depthAt (Δ := H :: Γ) Sentence.step z w
  have h := (ensure p (open1 ok)).conjRight
  have l := binaryComp Expression.valid _ _ xs (MP.left p) q
  have r := binaryComp Expression.valid _ _ xs (MP.right p) q
  have e := gateElim l (constantAt 1 xs) h
  have f := (gateElim r (constantAt 1 xs) e.conjRight).conjLeft
  have u := (use (PRA.under H ih) (WidthScan.less d (ltL i x y))).conjLeft.impElim e.conjLeft
  have v := (use (PRA.under H ih) (WidthScan.less d (ltR i x y))).conjLeft.impElim f
  exact .impIntro (Translation.moveWell
    ((Walk.Action.atom .shift d x y).eqTrans
      (Template.pairMove 1 (Walk.Action.shiftTerm d x).symmEq (Walk.Action.shiftTerm d y).symmEq)) (equalsOk u v))

def node1 (m d x : Term n) : Case m d (cons (.numeral 1) x) formClaim := by
  intro Γ ih
  let z := cons (.numeral 1) x
  let H := well (room m d) z
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  have nz := (ensure (MP.right (sourceAt Sentence.step z (room m d))) (open1 ok)).conjLeft
  exact .impIntro (change (u := Shift.form)
    (mapTwo .nodeCode (.refl _) (PairRange.nonempty nz).symmEq)
    (PRA.under _ ih) ok (split1 _ _ _ _))

def split2 (m d x y : Term n) : Case m d (cons (.numeral 2) (cons x y)) formClaim := by
  intro Γ ih
  let i : Term n := .numeral 2
  let z := cons i (cons x y)
  let w := room m d
  let H := well w z
  let xs := env Sentence.step z w
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  have p := MP.right (sourceAt (Δ := H :: Γ) Sentence.step z w)
  have q := depthAt (Δ := H :: Γ) Sentence.step z w
  have h := (ensure p (open2 ok)).conjRight
  have l := prior (MP.left p) q (WidthScan.less w (ltL i x y))
  have r := prior (MP.right p) q (WidthScan.less w (ltR i x y))
  have e := gateElim l (constantAt 1 xs) h
  have f := (gateElim r (constantAt 1 xs) e.conjRight).conjLeft
  have u := (use (PRA.under H ih) (WidthScan.less d (ltL i x y))).conjRight.conjRight.impElim e.conjLeft
  have v := (use (PRA.under H ih) (WidthScan.less d (ltR i x y))).conjRight.conjRight.impElim f
  exact .impIntro (Translation.moveWell
    (Walk.Action.connective .shift 1 (by decide) (by decide) d x y) (andOk u v))

def node2 (m d x : Term n) : Case m d (cons (.numeral 2) x) formClaim := by
  intro Γ ih
  let z := cons (.numeral 2) x
  let H := well (room m d) z
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  have nz := (ensure (MP.right (sourceAt Sentence.step z (room m d))) (open2 ok)).conjLeft
  exact .impIntro (change (u := Shift.form)
    (mapTwo .nodeCode (.refl _) (PairRange.nonempty nz).symmEq)
    (PRA.under _ ih) ok (split2 _ _ _ _))

def split3 (m d x y : Term n) : Case m d (cons (.numeral 3) (cons x y)) formClaim := by
  intro Γ ih
  let i : Term n := .numeral 3
  let z := cons i (cons x y)
  let w := room m d
  let H := well w z
  let xs := env Sentence.step z w
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  have p := MP.right (sourceAt (Δ := H :: Γ) Sentence.step z w)
  have q := depthAt (Δ := H :: Γ) Sentence.step z w
  have h := (ensure p (open3 ok)).conjRight
  have l := prior (MP.left p) q (WidthScan.less w (ltL i x y))
  have r := prior (MP.right p) q (WidthScan.less w (ltR i x y))
  have e := gateElim l (constantAt 1 xs) h
  have f := (gateElim r (constantAt 1 xs) e.conjRight).conjLeft
  have u := (use (PRA.under H ih) (WidthScan.less d (ltL i x y))).conjRight.conjRight.impElim e.conjLeft
  have v := (use (PRA.under H ih) (WidthScan.less d (ltR i x y))).conjRight.conjRight.impElim f
  exact .impIntro (Translation.moveWell
    (Walk.Action.connective .shift 2 (by decide) (by decide) d x y) (arrowOk u v))

def node3 (m d x : Term n) : Case m d (cons (.numeral 3) x) formClaim := by
  intro Γ ih
  let z := cons (.numeral 3) x
  let H := well (room m d) z
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  have nz := (ensure (MP.right (sourceAt Sentence.step z (room m d))) (open3 ok)).conjLeft
  exact .impIntro (change (u := Shift.form)
    (mapTwo .nodeCode (.refl _) (PairRange.nonempty nz).symmEq)
    (PRA.under _ ih) ok (split3 _ _ _ _))

end TimeTravelZF.Arithmetic.Certificate.Lifting
