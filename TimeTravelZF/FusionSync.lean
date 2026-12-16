import TimeTravelZF.FusionSlots

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Fusion
open Script.Scan ZF.Bisimulation Rename
open Commute (remS remT envS envT delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)

variable {a b r k t w d x y : Term n}

namespace Sync
variable {s : Scheme}

def rewrite (s : Scheme) (t w : Term n) (e : Proof Δ (.eq a b)) :
    Proof Δ (.eq (Rename.entry s.second a t w) (Rename.entry s.second b t w)) :=
  mapTwo (paramCourse (Renaming.step s.second)) (mapTwo .pairCode e (.refl _)) (.refl _)

def coord (h : Sync Δ s a r k t w) (x : Term n) :
    Proof Δ (.eq (act s.second w t (act s.first k r x)) (act s.direct k r x)) :=
  (mapThree (underBinders s.second)
    (mapThree (underBinders s.first) (.refl x) (.refl _) h.leftData)
    h.level h.rightData).eqTrans ((slot s x _).eqTrans
      (mapThree (underBinders s.direct) (.refl x) (.refl _) h.leftData.symmEq))

def atom (s : Scheme) (j : Nat) (lt : j < 2) (h : Sync Δ s (joinCode j a b) r k t w) :
    Proof Δ (agrees s (joinCode j a b) r k t w) :=
  (rewrite s t w (atAtom s.first j lt a b r k)).eqTrans
    ((atAtom s.second j lt _ _ t w).eqTrans
      ((mapTwo .nodeCode (.refl _) (mapTwo .pairCode (h.coord a) (h.coord b))).eqTrans
        (atAtom s.direct j lt a b r k).symmEq))

def negChild (h : Sync Δ s (negCode a) r k t w) : Sync Δ s a r k t w :=
  ⟨h.src.below (bodySmaller _ _),
    (h.dst.change (atNeg s.first a r k h.src.fits)).below (bodySmaller _ _), h.level,h.leftData,h.rightData⟩

def leftChild (h : Sync Δ s (sourceJoin a b) r k t w) : Sync Δ s a r k t w :=
  ⟨h.src.below (leftSmaller _ _ _),
    (h.dst.change (atJoin s.first a b r k h.src.fits)).below (leftSmaller _ _ _),h.level,h.leftData,h.rightData⟩

def rightChild (h : Sync Δ s (sourceJoin a b) r k t w) : Sync Δ s b r k t w :=
  ⟨h.src.below (rightSmaller _ _ _),
    (h.dst.change (atJoin s.first a b r k h.src.fits)).below (rightSmaller _ _ _),h.level,h.leftData,h.rightData⟩

def bindChild (h : Sync Δ s (existsCode a) r k t w) :
    Sync Δ s a (.unary .pred r) k (.unary .pred t) w := by
  have dst := h.dst.change (atExists s.first a r k h.src.fits)
  have l := bodySmaller (Δ := Δ) (.numeral 4) a
  have u := bodySmaller (Δ := Δ) (.numeral 4) (inner s a (.unary .pred r) k)
  exact ⟨h.src.bind l,dst.bind u,(dst.deeper u).eqTrans
    ((mapOne .succ h.level).eqTrans ((succAdd _ _).symmEq.eqTrans
      (mapTwo .add (h.src.deeper l).symmEq (.refl _)))),h.leftData,h.rightData⟩

def neg (h : Sync Δ s (negCode a) r k t w) (p : Proof Δ (agrees s a r k t w)) :
    Proof Δ (agrees s (negCode a) r k t w) := by
  have e := atNeg s.first a r k h.src.fits
  exact (rewrite s t w e).eqTrans ((atNeg s.second _ t w (h.dst.change e).fits).eqTrans
    ((mapTwo .nodeCode (.refl _) p).eqTrans (atNeg s.direct a r k h.src.fits).symmEq))

def join (h : Sync Δ s (sourceJoin a b) r k t w)
    (p : Proof Δ (agrees s a r k t w)) (u : Proof Δ (agrees s b r k t w)) :
    Proof Δ (agrees s (sourceJoin a b) r k t w) := by
  have e := atJoin s.first a b r k h.src.fits
  exact (rewrite s t w e).eqTrans ((atJoin s.second _ _ t w (h.dst.change e).fits).eqTrans
    ((mapTwo .nodeCode (.refl _) (mapTwo .pairCode p u)).eqTrans (atJoin s.direct a b r k h.src.fits).symmEq))

def bind (h : Sync Δ s (existsCode a) r k t w)
    (p : Proof Δ (agrees s a (.unary .pred r) k (.unary .pred t) w)) :
    Proof Δ (agrees s (existsCode a) r k t w) := by
  have e := atExists s.first a r k h.src.fits
  exact (rewrite s t w e).eqTrans ((atExists s.second _ t w (h.dst.change e).fits).eqTrans
    ((mapTwo .nodeCode (.refl _) p).eqTrans (atExists s.direct a r k h.src.fits).symmEq))

end Sync

end TreeScan.Fusion

end TimeTravelZF.Aux.Replay.Numeric.Internal
