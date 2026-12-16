import TimeTravelZF.JoinFields

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan ZF.Bisimulation

def translateJoin (e m : Program 1) (a b : Term n) :
    let f := Source.translateWith e m
    Proof Δ (.eq (.unary f (sourceJoin a b)) (sourceJoin (.unary f a) (.unary f b))) := by
  let f := translateStep e m
  let xs := joinArgs f a b
  have h := renderFields (Δ := Δ) f a b
  have body := binaryComp .pairCode _ _ xs h.left h.right
  refine (Unary.courseEq f _).eqTrans ?_
  unfold f translateStep
  exact skipLt 1 2 _ h.code (skipLt 2 1 _ h.code (binaryComp .nodeCode _ _ xs h.code
    (skipLt 3 0 _ h.code (takeLt 3 _ h.code body))))

def embedJoin (a b : Term n) :
    Proof Δ (.eq (.unary TriggerKeys.embedCode (sourceJoin a b))
      (targetJoin (.unary TriggerKeys.embedCode a) (.unary TriggerKeys.embedCode b))) := by
  let xs := joinArgs embedStep a b
  have h := renderFields (Δ := Δ) embedStep a b
  have tag := (binaryComp .add _ _ xs h.code (numeralEquation xs 6)).eqTrans (numeralSum 3 6)
  have body := binaryComp .pairCode _ _ xs h.left h.right
  refine (Unary.courseEq embedStep _).eqTrans ?_
  unfold embedStep
  exact skipLt 2 1 _ h.code (binaryComp .nodeCode _ _ xs tag
    (skipLt 3 0 _ h.code (takeLt 3 _ h.code body)))

def renderJoin (a b : Term n) :
    Proof Δ (.eq (rendered (sourceJoin a b)) (targetJoin (rendered a) (rendered b))) := by
  let f := Source.translate templates
  have h : Proof Δ (.eq (.unary f (sourceJoin a b)) (sourceJoin (.unary f a) (.unary f b))) :=
    translateJoin (Source.atomP templates.equality) (Source.atomP templates.membership) a b
  exact (renderOpen _).eqTrans ((mapOne TriggerKeys.embedCode h).eqTrans
    ((embedJoin _ _).eqTrans (mapTwo .nodeCode (.refl _)
      (mapTwo .pairCode (renderOpen a).symmEq (renderOpen b).symmEq))))

def sourceBinaryEq (s j : Nat) (a b g l r : Term n) :
    Proof Δ (.eq (.ternary (Source.binary templates s j) (.binary .pairCode a b) g
      (.binary .pairCode l r)) (Stock.cellTerm (.numeral s)
        (joinCode j (rendered a) (rendered b)) (translated g) l r)) := by
  let xs := input (.binary .pairCode a b) g (.binary .pairCode l r)
  have p : Proof Δ (.eq (.app (.proj 0) xs) (.binary .pairCode a b)) := .equation (.proj 0 xs)
  have q : Proof Δ (.eq (.app (.proj 2) xs) (.binary .pairCode l r)) := .equation (.proj 2 xs)
  have x := unaryComp (Source.render templates) _ xs
    ((unaryComp .leftCode _ xs p).eqTrans (pairFields.left _ _))
  have y := unaryComp (Source.render templates) _ xs
    ((unaryComp .rightCode _ xs p).eqTrans (pairFields.right _ _))
  have v := unaryComp (Δ := Δ) (Source.ctx templates) (.proj 1) xs (.equation (.proj 1 xs))
  exact buildCell s (fixedEq j (binaryComp .pairCode _ _ xs x y)) v
    ((unaryComp .leftCode _ xs q).eqTrans (pairFields.left _ _))
    ((unaryComp .rightCode _ xs q).eqTrans (pairFields.right _ _))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
