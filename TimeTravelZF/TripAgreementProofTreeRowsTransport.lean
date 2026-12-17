import TimeTravelZF.TripAgreementProofTreeRowsTerminal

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
namespace RebuildRows
open Library.Encode Source.Quote
open ObjectWalk Occurrence
variable {op : Program 2}
open Track.Batch (changeBody changeRight baseAt)
open Cert.Vault.Correspondence (agreement)
open Joint (mask maskPush)
open Library.Partial


open Cert.Vault.Dynamic (reveal)
open Cert.Vault.Dynamic.Project (splitPair)
open Pass (smallerBody smallerLeft smallerRight)

/-- Keep the original formula first, even when rebuilding in reverse. -/
def transport (op : Program 2) (k t g z y v : Term n) :=
  Formula.conj (.eq (Rename.Target.entry op g t k) z)
    (.conj (Internal.lower t g) (.conj (Internal.lower (fst k) t) (SlotMap.frames op k t y v)))

def packTransport (R : Rename.Room Δ g t k)
    (eq : Proof Δ (.eq (Rename.Target.entry op g t k) z))
    (fr : Proof Δ (SlotMap.frames op k t y v)) : Proof Δ (transport op k t g z y v) :=
  .conjIntro eq (.conjIntro R.fits (.conjIntro R.cap fr))

namespace Transport
variable (H : Proof Δ (transport op k t g z y v))
include H

def room : Rename.Room Δ g t k :=
  ⟨.conjLeft (.conjRight H),.conjLeft (.conjRight (.conjRight H))⟩

def frames : Proof Δ (SlotMap.frames op k t y v) :=
  .conjRight (.conjRight (.conjRight H))

def image (e : Proof Δ (.eq g a)) (out : Proof Δ (.eq (Rename.Target.entry op a t k) b)) :
    Proof Δ (.eq z b) :=
  (Proof.conjLeft H).symmEq.eqTrans ((mapTwo (paramCourse (Rename.Target.step op))
    (mapTwo .pairCode e (.refl _)) (.refl _)).eqTrans out)

def both (tag : Proof Δ (.eq (hd g) (.numeral 9))) :
    Proof Δ (.conj (transport op k t (lhs g) (lhs z) y v)
      (transport op k t (rhs g) (rhs z) y v)) := by
  have e := splitPair (j := 8) tag
  have out := image H e (Rename.Target.atJoin op _ _ t k (replaceBound (.refl _) e (room H).fits))
  have eq := (mapOne .rightCode (mapOne .pred out)).eqTrans (tailEq _ _)
  exact .conjIntro (packTransport ((room H).below (smallerLeft tag))
    ((mapOne .leftCode eq).eqTrans (pairFields.left _ _)).symmEq (frames H))
    (packTransport ((room H).below (smallerRight tag))
      ((mapOne .rightCode eq).eqTrans (pairFields.right _ _)).symmEq (frames H))

def object (a : Term n) (tag : Proof Δ (.eq (hd g) (.numeral 10))) :
    Proof Δ (transport op k (.unary .pred t) (tl g) (tl z)
      (Env.extended false y a) (Env.extended false v a)) := by
  have e := reveal (j := 9) tag
  have out := image H e (Rename.Target.atExists op _ t k (replaceBound (.refl _) e (room H).fits))
  have lt := smallerBody (m := 9) tag
  exact packTransport ((room H).bind lt)
    ((mapOne .rightCode (mapOne .pred out)).eqTrans (tailEq _ _)).symmEq
    (SlotMap.underObject a (room H) lt (frames H))

def number (a : Term n) (tag : Proof Δ (.eq (hd g) (.numeral 11))) :
    Proof Δ (transport op k t (tl g) (tl z) (Env.extended true y a) (Env.extended true v a)) := by
  have e := reveal (j := 10) tag
  have out := image H e (Signature.renamedBinder op _ t k (withinSelf (.numeral 11))
    (replaceBound (.refl _) e (room H).fits))
  exact packTransport ((room H).below (smallerBody (m := 10) tag))
    ((mapOne .rightCode (mapOne .pred out)).eqTrans (tailEq _ _)).symmEq
    (SlotMap.underNumber a (frames H))

end Transport

end RebuildRows
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
