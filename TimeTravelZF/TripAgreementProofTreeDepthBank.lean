import TimeTravelZF.TripAgreementProofTreeDepthConsecutive

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}

namespace Bank

def base (x : Term n) := hd (tl x)
def top (x : Term n) := hd (tl (tl x))
def owner (x : Term n) := hd (tl (tl (tl x)))

def safe (s x : Term n) :=
  Formula.conj (.eq x (Multi.row (base x) (top x) (owner x)))
    (.conj (above s (base x) (top x)) (validAt (count s) (owner x)))

def build (shape : Proof Δ (.eq x (Multi.row a b c)))
    (ceiling : Proof Δ (above s a b)) (bound : Proof Δ (validAt (count s) c)) :
    Proof Δ (safe s x) := by
  have ta := (mapOne .rightCode (mapOne .pred shape)).eqTrans (tailEq _ _)
  have tb := (mapOne .rightCode (mapOne .pred ta)).eqTrans (tailEq _ _)
  have tc := (mapOne .rightCode (mapOne .pred tb)).eqTrans (tailEq _ _)
  have ea := (mapOne .leftCode (mapOne .pred ta)).eqTrans (headEq _ _)
  have eb := (mapOne .leftCode (mapOne .pred tb)).eqTrans (headEq _ _)
  have ec := (mapOne .leftCode (mapOne .pred tc)).eqTrans (headEq _ _)
  exact .conjIntro (shape.eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode ea (mapTwo .nodeCode eb (mapTwo .nodeCode ec (.refl _))))).symmEq)
    (.conjIntro (move (.refl _) ea eb ceiling) (replaceBound (.refl _) (mapOne .succ ec.symmEq) bound))

def start (N s g : Term n) :
    let m := count s
    Proof Δ (safe (Multi.bankBoard N s g)
      (Multi.row (plus m (.numeral 3)) (plus m (.numeral 4)) (plus m (.numeral 6)))) :=
  build (.refl _) (created N s g) (.conjLeft (bankSelf N s g))

def ready (ok : Proof Δ (safe s x))
    (room : Proof Δ (Internal.lower (amount s) (.unary .succ .one))) :
    DrawReady Δ s (base x) := authorize (.conjLeft (.conjRight ok)) room

def asSlots (ok : Proof Δ (safe s x)) : Proof Δ (Row.slots (count s) x) := by
  have edge := Proof.conjLeft (Proof.conjLeft (Proof.conjRight ok))
  have last := Proof.conjRight (Proof.conjRight ok)
  exact Row.changeSlots (Proof.conjLeft ok).symmEq (Row.certify
    (Env.extend (.conjLeft edge) (Env.extend (.conjLeft (.conjRight edge))
      (Env.extend last (Env.emptyLive (extendBound last (incBound (fitOfGap (zeroAdd _)))))))))

def advance (N a k : Term n) (ok : Proof Δ (safe s x)) :
    Proof Δ (safe (output N s a k) x) :=
  .conjIntro (.conjLeft ok) (.conjIntro (draw N a k (.conjLeft (.conjRight ok)))
    (outputBase N a k (.conjRight (.conjRight ok))))

def shiftRow (a b c k : Term n) :
    Proof Δ (.eq (.binary sendCode (Multi.row a b c) k)
      (Multi.row (plus k a) (plus k b) (plus k c))) :=
  (Multi.sendRow _ _).eqTrans (mapTwo .nodeCode (.refl _)
    ((shiftCons _ _ _).eqTrans (mapTwo .nodeCode (.refl _)
      ((shiftCons _ _ _).eqTrans (mapTwo .nodeCode (.refl _)
        ((shiftCons _ _ _).eqTrans (mapTwo .nodeCode (.refl _) (shiftNil _))))))))

def send (a d u v k z : Term n) (ok : Proof Δ (safe s x)) :
    Proof Δ (safe (result s a d u v k z) (.binary sendCode x (width u))) :=
  build ((mapTwo sendCode (.conjLeft ok) (.refl _)).eqTrans (shiftRow _ _ _ _))
    (carry a d u v k z (.conjLeft (.conjRight ok)))
    (replaceBound (countTrip _ _ _ _ _ _ _).symmEq (.refl _)
      (Grid.offset _ (.conjRight (.conjRight ok))))

def resume (t a d v k z : Term n) (ok : Proof Δ (safe s x)) :
    Proof Δ (safe (result t a d (snd s) v k z) x) :=
  .conjIntro (.conjLeft ok) (.conjIntro (restore t a d v k z (.conjLeft (.conjRight ok)))
    (replaceBound (countTrip _ _ _ _ _ _ _).symmEq (.refl _)
      (oldBound t (.conjRight (.conjRight ok)))))
end Bank
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
