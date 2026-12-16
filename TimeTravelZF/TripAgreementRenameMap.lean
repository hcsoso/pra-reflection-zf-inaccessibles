import TimeTravelZF.TripAgreementRenameSlotInner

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
open TriggerKeys (keepFirst swapFirst)
open Joint (valid mask maskPush)

def Reads (op : Program 2) (y w : Term n) :=
  ∀ {Γ : List (Formula n)} (i : Term n),
    Proof Γ (.eq (Env.get y i) (Env.get w (.binary op i .zero)))

def byRead (f g s x : Term n) (read : Reads op y w) :
    Rule op (pair g .zero) (world f s x y) (world f s x w) where
  slot := by
    intro Γ r t i j D h
    have C := Joint.context (Δ := Γ) f s x y r
    have e := C.level.symmEq.eqTrans D
    have input := changeContext (.refl _) e (.refl _) (.refl _) (C.take h)
    have eq := (read (Γ := Γ) (Occurrence.index j (Rename.depth (pair g .zero) t))).eqTrans
      (mapTwo getDefault (.refl w) (mapTwo op (.refl _) (pairFields.right g .zero).symmEq))
    exact (Joint.context f s x w r).give (changeContext (.refl _) e.symmEq (.refl _) (.refl _)
      (Occurrence.right op (snd (pair g .zero)) input eq))

def mappedRight (read : Reads op (rise y) (rise w)) (old : Proof Δ (ObjectWalk.compare f g s x y)) :
    Proof Δ (ObjectWalk.compare f (.binary (Commute.targetRename op) g .zero) s x w) := by
  refine launch ?_ old
  simpa only [world,pair,rise,Term.rename_binary,Term.rename_zero] using
    byRead (rise f) (rise g) (rise s) (rise x) read

def atIndex (e : Proof Δ (.eq i j)) (eq : Proof Δ (.eq (.binary op j .zero) k))
    (val : Proof Δ (.eq (Env.get y j) (Env.get w k))) :
    Proof Δ (.eq (Env.get y i) (Env.get w (.binary op i .zero))) :=
  (mapTwo getDefault (.refl _) e).eqTrans (val.eqTrans (mapTwo getDefault (.refl _)
    ((mapTwo op e (.refl _)).eqTrans eq).symmEq))

def keepReads (a b y : Term n) : Reads keepFirst (push a y) (push a (push b y)) := by
  intro Γ i
  refine casesOf (P := .eq i .zero) (Q := .eq i (.unary .succ (.unary .pred i))) (zeroCases i) ?_ ?_
  · exact atIndex assumeEq Separate.keepHead ((Env.first _ _).eqTrans (Env.first _ _).symmEq)
  · exact atIndex assumeEq (Separate.keepSucc _) ((Env.next _ _ _).eqTrans
      ((Env.next _ _ _).symmEq.eqTrans (Env.next _ _ _).symmEq))
end Relabel
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
