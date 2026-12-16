import TimeTravelZF.PureAtoms

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Pure
open Script.Scan ZF.Bisimulation

open Commute (remS remT envS envT delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)



structure Sync (Δ : List (Formula n)) (a r k t w : Term n) where
  src : Rename.Room Δ a r k
  dst : Rename.Room Δ (image a) t w
  level : Proof Δ (.eq (Rename.depth k r) (Rename.depth w t))
  data : Proof Δ (.eq (.unary .rightCode k) (.unary .rightCode w))

def agrees (s : Program 2) (a r k t w : Term n) :=
  Formula.eq (image (Rename.entry s a r k)) (Rename.entry s (image a) t w)

namespace Sync
variable {a b r k t w : Term n}

def start (a v : Term n) : Sync Δ a a (Rename.key a v) (image a) (Rename.key (image a) v) :=
  ⟨Rename.initial _ _, Rename.initial _ _,
   ((mapTwo .sub (pairFields.left a v) (.refl a)).eqTrans (diffSelf _)).eqTrans
     ((mapTwo .sub (pairFields.left (image a) v) (.refl _)).eqTrans (diffSelf _)).symmEq,
   (pairFields.right a v).eqTrans (pairFields.right _ _).symmEq⟩

def negChild (h : Sync Δ (negCode a) r k t w) : Sync Δ a r k t w :=
  ⟨h.src.below (bodySmaller _ _), (h.dst.change (imageNeg a)).below (bodySmaller _ _),
   h.level, h.data⟩

def leftChild (h : Sync Δ (sourceJoin a b) r k t w) : Sync Δ a r k t w :=
  ⟨h.src.below (leftSmaller _ _ _), (h.dst.change (imageJoin a b)).below (leftSmaller _ _ _),
   h.level, h.data⟩

def rightChild (h : Sync Δ (sourceJoin a b) r k t w) : Sync Δ b r k t w :=
  ⟨h.src.below (rightSmaller _ _ _), (h.dst.change (imageJoin a b)).below (rightSmaller _ _ _),
   h.level, h.data⟩

def bindChild (h : Sync Δ (existsCode a) r k t w) :
    Sync Δ a (.unary .pred r) k (.unary .pred t) w := by
  have d := h.dst.change (imageExists a)
  have l := bodySmaller (Δ := Δ) (.numeral 4) a
  have u := bodySmaller (Δ := Δ) (.numeral 4) (image a)
  exact ⟨h.src.bind l, d.bind u, (h.src.deeper l).eqTrans
    ((mapOne .succ h.level).eqTrans (d.deeper u).symmEq), h.data⟩

def atom (s : Program 2) (j : Nat) (lt : j < 2)
    (h : Sync Δ (joinCode j a b) r k t w) : Proof Δ (agrees s (joinCode j a b) r k t w) := by
  have e := (Rename.atAtom s j lt a b r k).eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo .pairCode (mapThree (underBinders s) (.refl a) h.level h.data)
      (mapThree (underBinders s) (.refl b) h.level h.data)))
  exact (mapOne (Source.translate templates) e).eqTrans
    (atImageAtom s j lt a b t w h.dst).symmEq

def rewriteTarget (s : Program 2) (t w : Term n) (e : Proof Δ (.eq a b)) :
    Proof Δ (.eq (Rename.entry s a t w) (Rename.entry s b t w)) :=
  mapTwo (paramCourse (Renaming.step s)) (mapTwo .pairCode e (.refl _)) (.refl _)

variable {s : Program 2}

def neg (h : Sync Δ (negCode a) r k t w) (p : Proof Δ (agrees s a r k t w)) :
    Proof Δ (agrees s (negCode a) r k t w) := by
  have e := imageNeg (Δ := Δ) a
  have dst := (rewriteTarget s t w e).eqTrans (Rename.atNeg s _ _ _ (h.dst.change e).fits)
  exact (mapOne (Source.translate templates) (Rename.atNeg s _ _ _ h.src.fits)).eqTrans
    ((imageNeg _).eqTrans ((mapTwo .nodeCode (.refl _) p).eqTrans dst.symmEq))

def join (h : Sync Δ (sourceJoin a b) r k t w)
    (p : Proof Δ (agrees s a r k t w)) (q : Proof Δ (agrees s b r k t w)) :
    Proof Δ (agrees s (sourceJoin a b) r k t w) := by
  have e := imageJoin (Δ := Δ) a b
  have dst := (rewriteTarget s t w e).eqTrans (Rename.atJoin s _ _ _ _ (h.dst.change e).fits)
  exact (mapOne (Source.translate templates) (Rename.atJoin s _ _ _ _ h.src.fits)).eqTrans
    ((imageJoin _ _).eqTrans
      ((mapTwo .nodeCode (.refl _) (mapTwo .pairCode p q)).eqTrans dst.symmEq))

def bind (h : Sync Δ (existsCode a) r k t w)
    (p : Proof Δ (agrees s a (.unary .pred r) k (.unary .pred t) w)) :
    Proof Δ (agrees s (existsCode a) r k t w) := by
  have e := imageExists (Δ := Δ) a
  have dst := (rewriteTarget s t w e).eqTrans (Rename.atExists s _ _ _ (h.dst.change e).fits)
  exact (mapOne (Source.translate templates) (Rename.atExists s _ _ _ h.src.fits)).eqTrans
    ((imageExists _).eqTrans ((mapTwo .nodeCode (.refl _) p).eqTrans dst.symmEq))

end Sync
end TreeScan.Pure
end TimeTravelZF.Aux.Replay.Numeric.Internal
