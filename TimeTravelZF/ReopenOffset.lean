import TimeTravelZF.ReopenSlots

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Reopen
open Script.Scan ZF.Bisimulation Rename
open Commute (request args fields Fields remS remT envS envT delta deltaP deltaEq
  addZeros splitZeros deltaIntro deltaElim boundZero)

variable {a b r k t w d x y : Term n}

namespace Offset

def rewrite (t w : Term n) (e : Proof Δ (.eq a b)) :
    Proof Δ (.eq (Rename.entry instantiateIndex a t w) (Rename.entry instantiateIndex b t w)) :=
  mapTwo (paramCourse (Renaming.step instantiateIndex)) (mapTwo .pairCode e (.refl _)) (.refl _)

def coord (h : Offset Δ a r k t w) (x : Term n) :
    Proof Δ (.eq (act instantiateIndex w t (act liftIndex k r x)) x) :=
  (mapThree (underBinders instantiateIndex)
    (mapThree (underBinders liftIndex) (.refl x) h.level (.refl (.unary .rightCode k)))
    (.refl (depth w t)) h.data).eqTrans (cancelSlot _ _ _)

def atom (j : Nat) (lt : j < 2) (h : Offset Δ (joinCode j a b) r k t w) :
    Proof Δ (restores (joinCode j a b) r k t w) :=
  (rewrite t w (atAtom liftIndex j lt a b r k)).eqTrans
    ((atAtom instantiateIndex j lt _ _ t w).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (h.coord a) (h.coord b))))

def negChild (h : Offset Δ (negCode a) r k t w) : Offset Δ a r k t w :=
  ⟨h.src.below (bodySmaller _ _),
    (h.dst.change (atNeg liftIndex a r k h.src.fits)).below (bodySmaller _ _), h.level,h.data⟩

def leftChild (h : Offset Δ (sourceJoin a b) r k t w) : Offset Δ a r k t w :=
  ⟨h.src.below (leftSmaller _ _ _),
    (h.dst.change (atJoin liftIndex a b r k h.src.fits)).below (leftSmaller _ _ _),h.level,h.data⟩

def rightChild (h : Offset Δ (sourceJoin a b) r k t w) : Offset Δ b r k t w :=
  ⟨h.src.below (rightSmaller _ _ _),
    (h.dst.change (atJoin liftIndex a b r k h.src.fits)).below (rightSmaller _ _ _),h.level,h.data⟩

def bindChild (h : Offset Δ (existsCode a) r k t w) :
    Offset Δ a (.unary .pred r) k (.unary .pred t) w := by
  have dst := h.dst.change (atExists liftIndex a r k h.src.fits)
  have l := bodySmaller (Δ := Δ) (.numeral 4) a
  have u := bodySmaller (Δ := Δ) (.numeral 4) (liftedBody a (.unary .pred r) k)
  exact ⟨h.src.bind l,dst.bind u,(h.src.deeper l).eqTrans
    (mapOne .succ (h.level.eqTrans (dst.deeper u).symmEq)),h.data⟩

def neg (h : Offset Δ (negCode a) r k t w) (p : Proof Δ (restores a r k t w)) :
    Proof Δ (restores (negCode a) r k t w) := by
  have e := atNeg liftIndex a r k h.src.fits
  exact (rewrite t w e).eqTrans ((atNeg instantiateIndex _ t w (h.dst.change e).fits).eqTrans
    (mapTwo .nodeCode (.refl _) p))

def join (h : Offset Δ (sourceJoin a b) r k t w)
    (p : Proof Δ (restores a r k t w)) (u : Proof Δ (restores b r k t w)) :
    Proof Δ (restores (sourceJoin a b) r k t w) := by
  have e := atJoin liftIndex a b r k h.src.fits
  exact (rewrite t w e).eqTrans ((atJoin instantiateIndex _ _ t w (h.dst.change e).fits).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode p u)))

def bind (h : Offset Δ (existsCode a) r k t w)
    (p : Proof Δ (restores a (.unary .pred r) k (.unary .pred t) w)) :
    Proof Δ (restores (existsCode a) r k t w) := by
  have e := atExists liftIndex a r k h.src.fits
  exact (rewrite t w e).eqTrans ((atExists instantiateIndex _ t w (h.dst.change e).fits).eqTrans
    (mapTwo .nodeCode (.refl _) p))

end Offset

end TreeScan.Reopen
end TimeTravelZF.Aux.Replay.Numeric.Internal
