import TimeTravelZF.CertificateExchangeExpression

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Exchange
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth room normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}
open Recover (Kind ref small pos shiftLow shiftHigh)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up)
open Walk (Action)
set_option maxHeartbeats 1500000

open Lifting (open0 open1 open2 open3 open4 open5 ltL ltR openForm ensure)

def node0 (m d x : Term n) : Case m d (cons .zero x) formClaim := by
  intro Γ _
  let z := cons .zero x
  let w := scope m d
  let H := well w z
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  have e := (gateElim (MP.right (sourceAt Sentence.step z w))
    (Proof.equation (.zero (env Sentence.step z w))) (open0 ok)).conjLeft
  have v := mapTwo .nodeCode (.refl .zero) e
  exact .impIntro (move .form v.symmEq (.refl d) (meet .form
    (Action.falsum (.inst (arg m)) d) (Action.falsum .shift d)
    (Action.falsum .shift (.unary .succ d)) (Action.falsum (.inst (up (arg m))) d)))

def split1 (m d x y : Term n) : Case m d (cons (.numeral 1) (cons x y)) formClaim := by
  intro Γ ih
  let i : Term n := .numeral 1
  let z := cons i (cons x y)
  let w := scope m d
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
  exact .impIntro (meetBy .form
    (Action.atom (.inst (arg m)) d x y) (Action.atom .shift d _ _)
    (Action.atom .shift (.unary .succ d) x y)
    (Action.atom (.inst (up (arg m))) d _ _)
    (Template.pairMove 1 u v))

def node1 (m d x : Term n) : Case m d (cons (.numeral 1) x) formClaim := by
  intro Γ ih
  let z := cons (.numeral 1) x
  let H := well (scope m d) z
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  have nz := (ensure (MP.right (sourceAt Sentence.step z (scope m d))) (open1 ok)).conjLeft
  exact .impIntro (change (u := .form)
    (mapTwo .nodeCode (.refl _) (PairRange.nonempty nz).symmEq)
    (PRA.under _ ih) ok (split1 _ _ _ _))

def split2 (m d x y : Term n) : Case m d (cons (.numeral 2) (cons x y)) formClaim := by
  intro Γ ih
  let i : Term n := .numeral 2
  let z := cons i (cons x y)
  let w := scope m d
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
  exact .impIntro (meetBy .form
    (Action.connective (.inst (arg m)) 1 (by decide) (by decide) d x y) (Action.connective .shift 1 (by decide) (by decide) d _ _)
    (Action.connective .shift 1 (by decide) (by decide) (.unary .succ d) x y)
    (Action.connective (.inst (up (arg m))) 1 (by decide) (by decide) d _ _)
    (Template.pairMove 2 u v))

def node2 (m d x : Term n) : Case m d (cons (.numeral 2) x) formClaim := by
  intro Γ ih
  let z := cons (.numeral 2) x
  let H := well (scope m d) z
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  have nz := (ensure (MP.right (sourceAt Sentence.step z (scope m d))) (open2 ok)).conjLeft
  exact .impIntro (change (u := .form)
    (mapTwo .nodeCode (.refl _) (PairRange.nonempty nz).symmEq)
    (PRA.under _ ih) ok (split2 _ _ _ _))

def split3 (m d x y : Term n) : Case m d (cons (.numeral 3) (cons x y)) formClaim := by
  intro Γ ih
  let i : Term n := .numeral 3
  let z := cons i (cons x y)
  let w := scope m d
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
  exact .impIntro (meetBy .form
    (Action.connective (.inst (arg m)) 2 (by decide) (by decide) d x y) (Action.connective .shift 2 (by decide) (by decide) d _ _)
    (Action.connective .shift 2 (by decide) (by decide) (.unary .succ d) x y)
    (Action.connective (.inst (up (arg m))) 2 (by decide) (by decide) d _ _)
    (Template.pairMove 3 u v))

def node3 (m d x : Term n) : Case m d (cons (.numeral 3) x) formClaim := by
  intro Γ ih
  let z := cons (.numeral 3) x
  let H := well (scope m d) z
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  have nz := (ensure (MP.right (sourceAt Sentence.step z (scope m d))) (open3 ok)).conjLeft
  exact .impIntro (change (u := .form)
    (mapTwo .nodeCode (.refl _) (PairRange.nonempty nz).symmEq)
    (PRA.under _ ih) ok (split3 _ _ _ _))



end TimeTravelZF.Arithmetic.Certificate.Exchange
