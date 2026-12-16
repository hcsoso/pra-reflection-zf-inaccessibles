import TimeTravelZF.LinkCertShape

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Signature
variable {op : Program 2}
def pastTag {m : Nat} {ys : Fin m → Term n} {q v : Program m} (cut : Nat) (u : Program m)
    (tag : Proof Δ (.eq (.app q ys) t)) (hi : Proof Δ (Internal.lower t (.numeral cut)))
    (ok : Proof Δ (.eq (.app v ys) x)) :
    Proof Δ (.eq (.app (ifLt q (constNat m cut) u v) ys) x) :=
  takeZero _ _ _ ys ((binaryComp .sub _ _ ys (numeralEquation ys cut) tag).eqTrans
    ((mapTwo .sub (.refl _) hi.symmEq).eqTrans (subBound _ _))) ok

def atom (lo : Proof Δ (Internal.lower (.numeral 7) (hd f))) :
    Proof Δ (.conj (.eq (shape f) (push (hd f) .zero)) (.eq (Denials.rank f) .zero)) := by
  have pos := Proof.impElim (zeroCases _) (diffLive (incBound lo))
  have test : ∀ (ys : Fin 2 → Term n), Proof Δ (.eq (.app hdP ys) (hd f)) →
      ∀ (q : Program 2), Proof Δ (.eq (.app (ifLt hdP (constNat 2 8) (constNat 2 0) q) ys) .zero) := by
    intro ys tag q
    exact takeSucc _ _ _ ys ((binaryComp .sub _ _ ys (numeralEquation ys 8) tag).eqTrans pos)
      (numeralEquation ys 0)
  exact .conjIntro ((openShape _).eqTrans (mapTwo .nodeCode (.refl _)
    (test (params f) (firstEq (.equation (.proj 0 _))) _)))
    ((Denials.gradeOpen _).eqTrans
      (test (Denials.args f) (firstEq (.equation (.proj 0 _))) _))

def hi9 (hi : Proof Δ (Internal.lower t (.numeral 10))) : Proof Δ (Internal.lower t (.numeral 9)) :=
  extendBound hi (withinNext (withinSelf _))

def hi8 (hi : Proof Δ (Internal.lower t (.numeral 10))) : Proof Δ (Internal.lower t (.numeral 8)) :=
  extendBound (hi9 hi) (withinNext (withinSelf _))

def binder (a : Term n) (hi : Proof Δ (Internal.lower t (.numeral 10))) :
    Proof Δ (.conj (.eq (shape (push t a)) (push t (shape a)))
      (.eq (Denials.rank (push t a)) (Denials.rank a))) := by
  let ys := params (push t a)
  let zs := Denials.args (push t a)
  have e : Proof Δ (.eq (.app (.proj 0) ys) (push t a)) := .equation (.proj 0 ys)
  have g : Proof Δ (.eq (.app (.proj 0) zs) (push t a)) := .equation (.proj 0 zs)
  have tag := (firstEq e).eqTrans (headEq _ _)
  have tag' := (firstEq g).eqTrans (headEq _ _)
  have body := (ternaryComp .readTable _ (.proj 1) _ ys e (.equation (.proj 1 ys))
    ((moreEq e).eqTrans (tailEq _ _))).eqTrans (Unary.readBody shapeStep _ _)
  have rank := (ternaryComp .readTable _ (.proj 1) _ zs g (.equation (.proj 1 zs))
    ((moreEq g).eqTrans (tailEq _ _))).eqTrans (Unary.readBody Denials.gradeStep _ _)
  exact .conjIntro ((openShape _).eqTrans (mapTwo .nodeCode (headEq _ _)
    (pastTag 8 _ tag (hi8 hi) (pastTag 9 _ tag (hi9 hi) (pastTag 10 _ tag hi body)))))
    ((Denials.gradeOpen _).eqTrans (pastTag 8 _ tag' (hi8 hi)
      (pastTag 9 _ tag' (hi9 hi) (pastTag 10 _ tag' hi rank))))

def unbind (ok : Proof Δ (compatible (tagTerm 10 a) (tagTerm 10 b))) : Proof Δ (compatible a b) := by
  have l := binder (Δ := Δ) a (withinSelf (.numeral 10))
  have r := binder (Δ := Δ) b (withinSelf (.numeral 10))
  have e := (Proof.conjLeft l).symmEq.eqTrans ((Proof.conjLeft ok).eqTrans (.conjLeft r))
  exact .conjIntro ((tailEq _ _).symmEq.eqTrans
    ((mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _)))
    ((Proof.conjRight l).symmEq.eqTrans ((Proof.conjRight ok).eqTrans (.conjRight r)))
end Signature

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
