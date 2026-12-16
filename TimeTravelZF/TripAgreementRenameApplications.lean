import TimeTravelZF.TripAgreementRenameInduction

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Relabel
open Rename (act)
variable {op : Program 2}
open Joint (valid mask maskPush marked probe)

def liftRule (f g s x y a b : Term n) :
    Rule liftIndex (pair g b) (world f s x y) (world f s x (push a y)) where
  slot := by
    intro Γ r t i j D h
    have C := Joint.context (Δ := Γ) f s x y r
    have e := C.level.symmEq.eqTrans D
    have input := changeContext (.refl _) e (.refl _) (.refl _) (C.take h)
    exact (Joint.context f s x (push a y) r).give (changeContext (.refl _) e.symmEq
      (.refl _) (.refl _) (liftRight a (snd (pair g b)) input))

def instantiateRule (f g s x y b : Term n) :
    Rule instantiateIndex (pair g b) (world f s x (push (Env.get y b) y)) (world f s x y) where
  slot := by
    intro Γ r t i j D h
    have C := Joint.context (Δ := Γ) f s x (push (Env.get y b) y) r
    have e := C.level.symmEq.eqTrans D
    have input := changeContext (.refl _) e (.refl _)
      (mapTwo .nodeCode (mapTwo getDefault (.refl y) (pairFields.right g b).symmEq) (.refl y)) (C.take h)
    exact (Joint.context f s x y r).give (changeContext (.refl _) e.symmEq
      (.refl _) (.refl _) (instantiateRight (b := snd (pair g b)) input))

def lifted (a b : Term n) (old : Proof Δ (ObjectWalk.compare f g s x y)) :
    Proof Δ (ObjectWalk.compare f (.binary (Commute.targetRename liftIndex) g b) s x (push a y)) := by
  refine launch ?_ old
  simpa only [world,pair,push,rise,Term.rename_binary] using
    liftRule (rise f) (rise g) (rise s) (rise x) (rise y) (rise a) (rise b)

def instantiated (old : Proof Δ (ObjectWalk.compare f g s x (push (Env.get y b) y))) :
    Proof Δ (ObjectWalk.compare f (.binary (Commute.targetRename instantiateIndex) g b) s x y) := by
  refine launch ?_ old
  simpa only [world,pair,push,rise,Env.get,Term.rename_binary] using
    instantiateRule (rise f) (rise g) (rise s) (rise x) (rise y) (rise b)

def liftValid (a b : Term n) (old : Proof Δ (valid f g s x y)) :
    Proof Δ (valid f (.binary (Commute.targetRename liftIndex) g b) s x (push a y)) :=
  .conjIntro (lifted a b (.conjLeft old))
    (Pass.bindings (.refl _) (maskPush _ _) (lifted .one b (.conjRight old)))

def instantiateValid (arg : Proof Δ (inRange y b))
    (old : Proof Δ (valid f g s x (push (Env.get y b) y))) :
    Proof Δ (valid f (.binary (Commute.targetRename instantiateIndex) g b) s x y) := by
  have e := (mapTwo .nodeCode (marked arg) (.refl _)).eqTrans (maskPush (Env.get y b) y).symmEq
  exact .conjIntro (instantiated (.conjLeft old))
    (instantiated (Pass.bindings (.refl _) e (.conjRight old)))

def openAt (old : Proof Δ (valid (tagTerm 10 f) (tagTerm 10 g) s x y))
    (arg : Proof Δ (inRange y b)) (hit : Proof Δ (agrees s a (Env.get y b))) :
    Proof Δ (valid f (.binary (Commute.targetRename instantiateIndex) g b) s (push a x) y) :=
  instantiateValid arg (Joint.enter old hit)
end Relabel
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
