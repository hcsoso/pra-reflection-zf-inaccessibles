import TimeTravelZF.RenderedAction

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Rename
open ZF.Bisimulation Script.Scan

structure Sync (Δ : List (Formula n)) (a r k t w : Term n) where
  src : Room Δ a r k
  dst : Room Δ (rendered a) t w
  level : Proof Δ (.eq (depth k r) (depth w t))
  data : Proof Δ (.eq (.unary .rightCode k) (.unary .rightCode w))

def agrees (s : Program 2) (a r k t w : Term n) :=
  Formula.eq (rendered (entry s a r k)) (Target.entry s (rendered a) t w)

namespace Sync
variable {a b r k t w : Term n}

def start (a v : Term n) : Sync Δ a a (key a v) (rendered a) (key (rendered a) v) :=
  ⟨initial _ _, initial _ _,
   ((mapTwo .sub (pairFields.left a v) (.refl a)).eqTrans (diffSelf _)).eqTrans
     ((mapTwo .sub (pairFields.left (rendered a) v) (.refl _)).eqTrans (diffSelf _)).symmEq,
   (pairFields.right a v).eqTrans (pairFields.right _ _).symmEq⟩

def negChild (h : Sync Δ (negCode a) r k t w) : Sync Δ a r k t w :=
  ⟨h.src.below (bodySmaller _ _), (h.dst.change (renderNeg a)).below (bodySmaller _ _),
   h.level, h.data⟩

def leftChild (h : Sync Δ (sourceJoin a b) r k t w) : Sync Δ a r k t w :=
  ⟨h.src.below (leftSmaller _ _ _), (h.dst.change (renderJoin a b)).below (leftSmaller _ _ _),
   h.level, h.data⟩

def rightChild (h : Sync Δ (sourceJoin a b) r k t w) : Sync Δ b r k t w :=
  ⟨h.src.below (rightSmaller _ _ _), (h.dst.change (renderJoin a b)).below (rightSmaller _ _ _),
   h.level, h.data⟩

def bindChild (h : Sync Δ (existsCode a) r k t w) :
    Sync Δ a (.unary .pred r) k (.unary .pred t) w := by
  have d := h.dst.change (renderExists a)
  have l := bodySmaller (Δ := Δ) (.numeral 4) a
  have u := bodySmaller (Δ := Δ) (.numeral 10) (rendered a)
  exact ⟨h.src.bind l, d.bind u, (h.src.deeper l).eqTrans
    ((mapOne .succ h.level).eqTrans (d.deeper u).symmEq), h.data⟩

def atom (s : Program 2) (j : Nat) (lt : j < 2)
    (h : Sync Δ (joinCode j a b) r k t w) : Proof Δ (agrees s (joinCode j a b) r k t w) := by
  have e := (atAtom s j lt a b r k).eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo .pairCode (mapThree (underBinders s) (.refl a) h.level h.data)
      (mapThree (underBinders s) (.refl b) h.level h.data)))
  exact (mapOne (Source.render templates) e).eqTrans
    (Target.atRenderedAtom s j lt a b t w h.dst).symmEq

def rewriteTarget (s : Program 2) (t w : Term n) (e : Proof Δ (.eq a b)) :
    Proof Δ (.eq (Target.entry s a t w) (Target.entry s b t w)) :=
  mapTwo (paramCourse (Target.step s)) (mapTwo .pairCode e (.refl _)) (.refl _)

variable {s : Program 2}

def neg (h : Sync Δ (negCode a) r k t w) (p : Proof Δ (agrees s a r k t w)) :
    Proof Δ (agrees s (negCode a) r k t w) := by
  have e := renderNeg (Δ := Δ) a
  have dst := (rewriteTarget s t w e).eqTrans (Target.atNeg s _ _ _ (h.dst.change e).fits)
  exact (mapOne (Source.render templates) (atNeg s _ _ _ h.src.fits)).eqTrans
    ((renderNeg _).eqTrans ((mapTwo .nodeCode (.refl _) p).eqTrans dst.symmEq))

def join (h : Sync Δ (sourceJoin a b) r k t w)
    (p : Proof Δ (agrees s a r k t w)) (q : Proof Δ (agrees s b r k t w)) :
    Proof Δ (agrees s (sourceJoin a b) r k t w) := by
  have e := renderJoin (Δ := Δ) a b
  have dst := (rewriteTarget s t w e).eqTrans (Target.atJoin s _ _ _ _ (h.dst.change e).fits)
  exact (mapOne (Source.render templates) (atJoin s _ _ _ _ h.src.fits)).eqTrans
    ((renderJoin _ _).eqTrans
      ((mapTwo .nodeCode (.refl _) (mapTwo .pairCode p q)).eqTrans dst.symmEq))

def bind (h : Sync Δ (existsCode a) r k t w)
    (p : Proof Δ (agrees s a (.unary .pred r) k (.unary .pred t) w)) :
    Proof Δ (agrees s (existsCode a) r k t w) := by
  have e := renderExists (Δ := Δ) a
  have dst := (rewriteTarget s t w e).eqTrans (Target.atExists s _ _ _ (h.dst.change e).fits)
  exact (mapOne (Source.render templates) (atExists s _ _ _ h.src.fits)).eqTrans
    ((renderExists _).eqTrans ((mapTwo .nodeCode (.refl _) p).eqTrans dst.symmEq))

end Sync
end TreeScan.Rename
end TimeTravelZF.Aux.Replay.Numeric.Internal
