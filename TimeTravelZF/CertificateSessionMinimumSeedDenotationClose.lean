import TimeTravelZF.CertificateSessionMinimumSeedDenotationValid
import TimeTravelZF.TripAgreementFusionFold

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDenotation
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
open Translation (split leftAt rightAt fromLeft fromRight fromTail fromDeeper)
open DenialCode (termP atomP formP)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b d m i : Term n}
set_option maxHeartbeats 1000000

open TreeScan.Library
open TreeScan.Library.Partial (protectSlot zeroSlot)
open TreeScan.Travel (fst snd)
open Inaccessible.Induction.Transfer
open Script.Scan TreeScan Lowering
open TreeScan.Travel.Inputs.Archive.Links.Cert.Vault.Special.Mixed (selectLive selectZero)
namespace TermLink
variable {u t p q r : Term n}

def close (d u a : Term n) := Term.binary Partial.closeCode a (TreeScan.Travel.pair d u)
def link (d u v a b : Term n) := Formula.eq (close d u a) (close d v b)

def protect (d u x : Term n) :
    Proof Δ (.eq (close d u (tagTerm 0 x))
      (.ternary .ifZero (.binary .sub d x)
        (tagTerm 0 (Env.get u (.binary .sub x d))) (tagTerm 1 x))) := by
  let ys := slots x (TreeScan.Travel.pair d u)
  have e : Proof Δ (.eq (.app (.proj 0) ys) x) := .equation (.proj 0 ys)
  have p : Proof Δ (.eq (.app (.proj 1) ys) (TreeScan.Travel.pair d u)) := .equation (.proj 1 ys)
  have l := (unaryComp .leftCode _ ys p).eqTrans (pairFields.left _ _)
  have r := (unaryComp .rightCode _ ys p).eqTrans (pairFields.right _ _)
  exact (Partial.lowEq protectSlot zeroSlot _ _).eqTrans
    (ternaryComp .ifZero _ _ _ ys (binaryComp .sub _ _ ys l e)
      (fixedEq 0 (binaryComp getDefault _ _ ys r (binaryComp .sub _ _ ys e l))) (fixedEq 1 e))

def bound (u v : Term n) (h : Proof Δ (lower d (.unary .succ x))) :
    Proof Δ (link d u v (tagTerm 0 x) (tagTerm 0 x)) := by
  have e := diffLive h
  exact (protect d u x).eqTrans ((selectLive _ _ e).eqTrans
    ((selectLive _ _ e).symmEq.eqTrans (protect d v x).symmEq))

def free (u : Term n) (h : Proof Δ (lower x d))
    (get : Proof Δ (.eq (Env.get v (.binary .sub x d)) y)) :
    Proof Δ (link d u v (Literal.numeral y) (tagTerm 0 x)) := by
  have read := (protect (Δ := Δ) d v x).eqTrans
    ((selectZero _ _ (Template.Root.cancel h)).eqTrans (mapTwo .nodeCode (.refl _) get))
  exact (Literal.evaluate y (TreeScan.Travel.pair d u)).conjRight.eqTrans read.symmEq

def zeroAt (d u : Term n) :
    Proof Δ (.eq (close d u (tagTerm 1 .zero)) (tagTerm 0 .zero)) :=
  (Partial.highEq protectSlot zeroSlot _ _).eqTrans
    (fixedEq 0 (.equation (.zero (slots .zero (TreeScan.Travel.pair d u)))))

def zero (d u v : Term n) : Proof Δ (link d u v (tagTerm 1 .zero) (tagTerm 1 .zero)) :=
  (zeroAt d u).eqTrans (zeroAt d v).symmEq

def incNode (e : Proof Δ (.eq (.binary Partial.closeCode a r) x)) :
    Proof Δ (.eq (.binary Partial.closeCode (tagTerm 2 a) r) (Fusion.incAt x)) := by
  have k := Partial.index (Δ := Δ) protectSlot zeroSlot 2 a r
  have u := Partial.get (Partial.data (Δ := Δ) protectSlot zeroSlot 2 a r) (bodySmaller _ _)
  exact (courseEquation (Partial.step protectSlot zeroSlot) _ r).eqTrans
    (skipLt 1 1 _ k (skipLt 2 0 _ k (takeLt 2 _ k (Fusion.incOut (u.eqTrans e)))))

def binNode (m : Bool) (e : Proof Δ (.eq (.binary Partial.closeCode a r) x)) (h : Proof Δ (.eq (.binary Partial.closeCode b r) y)) :
    Proof Δ (.eq (.binary Partial.closeCode (joinCode (Partial.key m) a b) r) (Fusion.binAt m x y)) := by
  let ts := Partial.inputs protectSlot zeroSlot (joinCode (Partial.key m) a b) r
  have k := Partial.index (Δ := Δ) protectSlot zeroSlot (Partial.key m) (TreeScan.Travel.pair a b) r
  have p := Partial.data (Δ := Δ) protectSlot zeroSlot (Partial.key m) (TreeScan.Travel.pair a b) r
  have l := Partial.get ((unaryComp .leftCode _ ts p).eqTrans (pairFields.left _ _)) (leftSmaller _ _ _)
  have z := Partial.get ((unaryComp .rightCode _ ts p).eqTrans (pairFields.right _ _)) (rightSmaller _ _ _)
  have out := Fusion.binOut m (l.eqTrans e) (z.eqTrans h)
  refine (courseEquation (Partial.step protectSlot zeroSlot) _ r).eqTrans ?_
  cases m
  · exact skipLt 1 2 _ k (skipLt 2 1 _ k (skipLt 3 0 _ k (takeLt 3 _ k out)))
  · exact skipLt 1 3 _ k (skipLt 2 2 _ k (skipLt 3 1 _ k (skipLt 4 0 _ k out)))

def succ (h : Proof Δ (link d u v a b)) :
    Proof Δ (link d u v (tagTerm 2 a) (tagTerm 2 b)) :=
  (incNode (a := a) (r := TreeScan.Travel.pair d u) h).eqTrans
    (incNode (a := b) (r := TreeScan.Travel.pair d v) (.refl _)).symmEq

def binary (m : Bool) (l : Proof Δ (link d u v a b)) (h : Proof Δ (link d u v x y)) :
    Proof Δ (link d u v (joinCode (Partial.key m) a x) (joinCode (Partial.key m) b y)) :=
  (binNode (a := a) (b := x) (r := TreeScan.Travel.pair d u) m l h).eqTrans
    (binNode (a := b) (b := y) (r := TreeScan.Travel.pair d v) m (.refl _) (.refl _)).symmEq
end TermLink

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation
