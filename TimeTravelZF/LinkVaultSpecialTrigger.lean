import TimeTravelZF.LinkVaultSpecialBirth

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Special
variable {frame deps kind key : Term n}
open Birth
def frameAt (w m h c : Term n) (tag offset : Nat) :=
  Env.saved w (plus m (.numeral offset)) (pair (tagTerm tag c) (plus h (.numeral offset)))

def recordAt (w m h c : Term n) (tag offset shift : Nat) :=
  Term.binary TriggerRecord.saveDenial (plus m (.numeral shift)) (frameAt w m h c tag offset)

def recordEq (w m h c : Term n) (tag offset shift : Nat) :
    let size := leftCode.apply₁ (.proj 1 : Program 3)
    let time := rightCode.apply₁ (.proj 1 : Program 3)
    let code := TriggerRecord.atWidth (Plans.inc size shift) (Plans.inc size offset)
      (fixed tag (.proj 2)) (Plans.inc time offset)
    Proof Δ (.eq (.ternary code w (pair m h) c) (recordAt w m h c tag offset shift)) := by
  let ys := input w (pair m h) c
  have fr : Proof Δ (.eq (.app (.proj 0) ys) w) := .equation (.proj 0 ys)
  have sizes : Proof Δ (.eq (.app (.proj 1) ys) (pair m h)) := .equation (.proj 1 ys)
  have arg : Proof Δ (.eq (.app (.proj 2) ys) c) := .equation (.proj 2 ys)
  have width := binaryComp .add _ _ ys (firstField sizes) (numeralEquation ys shift)
  have point := binaryComp .add _ _ ys (firstField sizes) (numeralEquation ys offset)
  have time := binaryComp .add _ _ ys (secondField sizes) (numeralEquation ys offset)
  exact binaryComp TriggerRecord.saveDenial _ _ ys width
    (ternaryComp TriggerRecord.saveFrame _ _ _ ys fr point
      (binaryComp .pairCode _ _ ys (fixedEq tag arg) time))

def insertionEq (w m h c : Term n) :
    Proof Δ (.eq (.ternary TriggerRecord.insertion w (pair m h) c)
      (pair (recordAt w m h c 3 1 4) (recordAt w m h c 4 1 8))) :=
  binaryComp .pairCode _ _ (input w (pair m h) c) (recordEq _ _ _ _ 3 1 4) (recordEq _ _ _ _ 4 1 8)

def collectionEq (w m h c : Term n) :
    Proof Δ (.eq (.ternary TriggerRecord.collection w (pair m h) c) (recordAt w m h c 5 5 8)) :=
  recordEq _ _ _ _ 5 5 8

def routed (w m h c p pc : Term n) (tag offset : Nat) :
    Proof Δ (routes p .zero pc (frameAt w m h c tag offset)) :=
  specialRoute _ _ (savedLive _ _ _ (nodeLive _ _))

def advanceWidth (N s x : Term n) (k : Nat) :
    Proof Δ (.eq (count (output N s x (.numeral k))) (plus (count s) (.numeral (k+k)))) :=
  (outputCount _ _ _ _).eqTrans ((addAssoc _ _ _).eqTrans (mapTwo .add (.refl _) (numeralSum k k)))

def atBirth (N x w h c : Term n) (tag offset shift : Nat)
    (len : Proof Δ (.eq (count s) (plus m (.numeral shift)))) :
    let j := count (originAt N s x)
    Proof Δ (.eq (recordAt w m h c tag offset shift)
      (Travel.denial j (.unary .succ j) (frameAt w m h c tag offset) .zero)) :=
  (mapTwo TriggerRecord.saveDenial len.symmEq (.refl _)).eqTrans (physical _ _ _ _)
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
