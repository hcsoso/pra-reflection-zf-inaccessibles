import TimeTravelZF.CertificateSessionMinimumSeedLinkCreditVariable

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.Root
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open ClaimCode TreeScan
open Template (Row pairMove)
open ClaimCode.Matching (linksAt numbers)
open ClaimCode.Path (fromEnv packed component componentOk)
open ClaimCode.Path.ArithmeticRead (directValid)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n : Nat} {Δ : List (Formula n)} {w g m i j k p d x y : Term n}
set_option maxHeartbeats 1250000

open ClaimCode.Path.ArithmeticRead (Equality accepted)
open ClaimCode.Path (raised projectLow projectPlus)
open Translation (split)
open Walk (Action)
open TreeScan.Travel (fst snd pair)
open Bounds (inTerm inAtom inForm)
open SeedDescent.DepthFold (Blueprint Contract Check)
variable {a b t z q : Term n} {back : Bool}

namespace Scope

open ClaimCode.Path.ArithmeticRead (binAction)
open ClaimCode.Path.ArithmeticRead.Logic (transfer Link openLink
  equalLink lessLink retarget less lessAction formMove)

def zeroRead (back : Bool) (m d : Term n) (h : Proof Δ (.eq x .zero)) :
    Proof Δ (.eq (readTerm back m d (cons .one x)) zeroCode) := by
  cases back with
  | false =>
    have e := (mapTwo Projected.termP (mapTwo .nodeCode (.refl .one) h) (.refl d)).eqTrans
      (TupleSyntax.zeroEq d)
    exact (Template.Root.congr (.inst (tuple m)) d e).eqTrans (Template.Root.fixedZero _ _)
  | true =>
    have e := (mapTwo Target.termP (mapTwo .nodeCode (.refl .one) h) (.refl d)).eqTrans
      (Translation.zeroEq d)
    exact (Template.Root.congr .shift d e).eqTrans (Template.Root.fixedZero _ _)

def succRead (back : Bool) (m d x : Term n) :
    Proof Δ (.eq (readTerm back m d (cons (.numeral 2) x))
      (Path.unary .succ (readTerm back m d x))) := by
  cases back with
  | false => exact (Template.Root.congr (.inst (tuple m)) d (TupleSyntax.succEq x d)).eqTrans (Path.unaryAction .succ _ (.refl _))
  | true => exact (Template.Root.congr .shift d (Translation.succEq x d)).eqTrans (Path.unaryAction .succ _ (.refl _))

def binaryRead (back : Bool) (m d : Term n) (f : Program 2)
    (e : Proof Δ (.eq (TupleSyntax.arithmetic t d)
      (TupleSyntax.bin (program f) (TupleSyntax.arithmetic a d) (TupleSyntax.arithmetic b d))))
    (r : Proof Δ (.eq (Translation.arithmetic t d)
      (Translation.bin (program f) (Translation.arithmetic a d) (Translation.arithmetic b d)))) :
    Proof Δ (.eq (readTerm back m d t)
      (TupleSyntax.bin (program f) (readTerm back m d a) (readTerm back m d b))) := by
  cases back with
  | false => exact (Template.Root.congr (.inst (tuple m)) d e).eqTrans (binAction _ _ (.refl _) (.refl _))
  | true => exact (Template.Root.congr .shift d r).eqTrans (binAction _ _ (.refl _) (.refl _))

def literal (back : Bool) (ctx : Proof Δ (envOk (widthAt m d) g)) (e : Proof Δ (.eq x .zero)) :
    Terms Δ back m g d (cons .one x) := by
  have h := literalOk (Δ := Δ) (widthAt m d)
  let s : Equality Δ (widthAt m d) g zeroCode zeroCode := ⟨h,h,⟨_,reflRow ctx h⟩⟩
  exact s.cast (zeroRead _ _ _ e) (zeroRead _ _ _ e)

def successor (ctx : Proof Δ (envOk (widthAt m d) g)) (s : Terms Δ back m g d x) :
    Terms Δ back m g d (cons (.numeral 2) x) :=
  (Equality.succ ctx s).cast (succRead _ _ _ _) (succRead _ _ _ _)

def plus (ctx : Proof Δ (envOk (widthAt m d) g)) (l : Terms Δ back m g d x) (r : Terms Δ back m g d y) :
    Terms Δ back m g d (split (.numeral 3) x y) :=
  (Equality.combine .add ctx l r).cast
    (binaryRead _ m d .add (TupleSyntax.addEq x y d) (Translation.addEq x y d))
    (binaryRead _ m d .add (TupleSyntax.addEq x y d) (Translation.addEq x y d))

def times (ctx : Proof Δ (envOk (widthAt m d) g)) (l : Terms Δ back m g d x) (r : Terms Δ back m g d y) :
    Terms Δ back m g d (split (.numeral 4) x y) :=
  (Equality.combine .mul ctx l r).cast
    (binaryRead _ m d .mul (TupleSyntax.mulEq x y d) (Translation.mulEq x y d))
    (binaryRead _ m d .mul (TupleSyntax.mulEq x y d) (Translation.mulEq x y d))

def Relation (Δ : List (Formula n)) (back : Bool) (m g d x : Term n) :=
  Link Δ (widthAt m d) g (atom back m d x) (atom (!back) m d x)

def sameRead (back : Bool) (m d x y : Term n) :
    Proof Δ (.eq (atom back m d (split .zero x y))
      (equals (readTerm back m d x) (readTerm back m d y))) := by
  cases back with
  | false => exact (formMove d (tuple m) (TupleSyntax.sameEq x y d)).eqTrans (Action.atom _ _ _ _)
  | true => exact (mapTwo Shift.form (Translation.sameEq x y d) (.refl d)).eqTrans (Action.atom .shift _ _ _)

def same (ctx : Proof Δ (envOk (widthAt m d) g)) (l : Terms Δ back m g d x) (r : Terms Δ back m g d y) :
    Relation Δ back m g d (split .zero x y) :=
  openLink (retarget (sameRead _ _ _ _ _) (sameRead _ _ _ _ _) (equalLink ctx l r).accept)

def smallerRead (back : Bool) (m d x y : Term n) :
    Proof Δ (.eq (atom back m d (split .one x y))
      (less (readTerm back m d x) (readTerm back m d y))) := by
  cases back with
  | false => exact (formMove d (tuple m) (TupleSyntax.smallerEq x y d)).eqTrans (lessAction _ _ _ _)
  | true => exact (mapTwo Shift.form (Translation.smallerEq x y d) (.refl d)).eqTrans (lessAction .shift _ _ _)

def smaller (ctx : Proof Δ (envOk (widthAt m d) g)) (l : Terms Δ back m g d x) (r : Terms Δ back m g d y) :
    Relation Δ back m g d (split .one x y) :=
  openLink (retarget (smallerRead _ _ _ _ _) (smallerRead _ _ _ _ _) (lessLink ctx l r).accept)

end Scope

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.Root
