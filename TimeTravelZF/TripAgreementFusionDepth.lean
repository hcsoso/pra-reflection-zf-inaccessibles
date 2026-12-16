import TimeTravelZF.TripAgreementFusionTerm

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Fusion
open Library Library.Partial Lowering
open Inputs
open Inputs.Archive.Links.Cert.Vault.Dynamic (Across two)
variable {ys zs : Fin 3 → Term n} {P Q : Program 3}
namespace Form
open Inputs.Archive.Links.Cert.Vault
variable {mode : Bool}

def frame (f d v : Term n) := pair (plus f d) v
def run (mode : Bool) (f d v : Term n) := Walk.entry mode f f (frame f d v)

def room (f d v : Term n) : Rename.Room Δ f f (frame f d v) :=
  ⟨withinSelf _,replaceBound (pairFields.left _ _).symmEq (.refl _)
    (fitOfGap (.refl (plus f d)))⟩

def depth (f d v : Term n) : Proof Δ (.eq (Rename.depth (frame f d v) f) d) :=
  (mapTwo .sub (pairFields.left _ _) (.refl _)).eqTrans (cancelFirst _ _)

def normalize (mode : Bool) (L : Rename.Room Δ f r u)
    (e : Proof Δ (.eq (Rename.depth u r) d)) (p : Proof Δ (.eq (snd u) v)) :
    Proof Δ (.eq (Walk.entry mode f r u) (run mode f d v)) :=
  Dynamic.independent mode L (room f d v) (e.eqTrans (depth f d v).symmEq)
    (p.eqTrans (pairFields.right _ _).symmEq)

def start (mode : Bool) (f v : Term n) :
    Proof Δ (.eq (.binary (Walk.run mode) f v) (run mode f .zero v)) :=
  (Walk.start mode f v).eqTrans (normalize mode (Rename.initial _ _)
    (Walk.beginAt f v).depth (pairFields.right _ _))

def congr (mode : Bool) (ef : Proof Δ (.eq f g)) (ed : Proof Δ (.eq d k))
    (ev : Proof Δ (.eq v w)) : Proof Δ (.eq (run mode f d v) (run mode g k w)) :=
  mapTwo (paramCourse (Walk.step mode)) (mapTwo .pairCode ef ef)
    (mapTwo .pairCode (mapTwo .add ef ed) ev)

def sub (mode : Bool) (d v : Term n) (lt : Proof Δ (Internal.lower f (.unary .succ a))) :
    Proof Δ (.eq (Walk.entry mode a f (frame f d v)) (run mode a d v)) :=
  normalize mode ((room f d v).below lt) (depth _ _ _) (pairFields.right _ _)

def bind (mode : Bool) (d v : Term n) (lt : Proof Δ (Internal.lower f (.unary .succ a))) :
    Proof Δ (.eq (Walk.entry mode a (.unary .pred f) (frame f d v))
      (run mode a (.unary .succ d) v)) :=
  normalize mode ((room f d v).bind lt)
    (((room f d v).deeper lt).eqTrans (mapOne .succ (depth _ _ _))) (pairFields.right _ _)

def result (mode : Bool) (a f d v : Term n) :
    Proof Δ (.eq (Walk.result mode a f (frame f d v)) (.binary (Walk.op mode) a (pair d v))) :=
  mapTwo (Walk.op mode) (.refl _) (mapTwo .pairCode (depth _ _ _) (pairFields.right _ _))

def goal (f d w x : Term n) :=
  Formula.eq (run false (run true f (.unary .succ d) w) d x) (run true f d (push x w))

def transfer (e : Proof Δ (.eq f g)) (h : Proof Δ (goal g d w x)) :
    Proof Δ (goal f d w x) :=
  (congr false (congr true e (.refl _) (.refl _)) (.refl _) (.refl _)).eqTrans
    (h.eqTrans (congr true e.symmEq (.refl _) (.refl _)))

def changeDepth (e : Proof Δ (.eq d k)) (h : Proof Δ (goal f d w x)) :
    Proof Δ (goal f k w x) :=
  (congr false (congr true (.refl _) (mapOne .succ e.symmEq) (.refl _)) e.symmEq (.refl _)).eqTrans
    (h.eqTrans (congr true (.refl _) e (.refl _)))
end Form
end Fusion

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
