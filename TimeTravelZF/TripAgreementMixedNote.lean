import TimeTravelZF.TripAgreementMixedReturn

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Mixed
open Joint
def onNote (s t h x m : Term n) :=
  exactRows s (Annotation.page t) (Annotation.keyData t) (Annotation.pivot t) h x m

def onEncoded (p z j d k l w q : Term n) (ok : Proof Δ (exactRows s u a v h x m)) :
    Proof Δ (onNote s (Annotation.encode p z j a d u v k l w q) h x m) := by
  have E := Proof.refl (Δ := Δ) (Annotation.encode p z j a d u v k l w q)
  have key := Annotation.head (Annotation.tail (Annotation.tail (Annotation.tail E)))
  have hist := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode key))
  have sel := Proof.conjRight ok
  exact .conjIntro (Rows.onEncoded _ _ _ _ _ _ _ _ (.conjLeft ok))
    (.conjIntro (.conjLeft sel) (.conjIntro (.conjLeft (.conjRight sel))
      ((mapTwo (Inputs.check (Inputs.inspect Rows.lookupTest)) (.refl _)
        (mapTwo .pairCode hist (.refl _))).eqTrans (.conjRight (.conjRight sel)))))

def saveNote (N t w : Term n) (early : Proof Δ (Env.live (count s) h)) :
    Proof Δ (onNote (post N s t .zero) (Archive.Links.Cert.Vault.Special.Mixed.note N s t w) h h h) :=
  onEncoded _ _ _ _ _ _ _ _ (save N t early)

def moveNote (b c t p j z : Term n) (ok : Proof Δ (onNote s r h x m)) :
    Proof Δ (onNote (result s b c t p j z) (Archive.moved b t r) h x (shift m (width t))) :=
  onEncoded _ _ _ _ _ _ _ _ (move b c t p j z ok)

def drawNote (N t k : Term n) (ok : Proof Δ (onNote s r h x m)) :
    Proof Δ (onNote (output N s t k) r h x m) :=
  draw N t k ok

def ready (s r h x m : Term n) := Formula.conj (onNote s r h x m) (.eq (mask m) (mask x))

def born (N t w : Term n) (early : Proof Δ (Env.live (count s) h)) :
    Proof Δ (ready (post N s t .zero) (Archive.Links.Cert.Vault.Special.Mixed.note N s t w) h h h) :=
  .conjIntro (saveNote _ _ _ early) (.refl _)

def later (N t k : Term n) (ok : Proof Δ (ready s r h x m)) :
    Proof Δ (ready (output N s t k) r h x m) :=
  .conjIntro (drawNote N t k (.conjLeft ok)) (.conjRight ok)

def copied (b c t p j z : Term n) (ok : Proof Δ (ready s r h x m)) :
    Proof Δ (ready (result s b c t p j z) (Archive.moved b t r) h x (shift m (width t))) :=
  .conjIntro (moveNote b c t p j z (.conjLeft ok)) ((maskShift _ _).eqTrans (.conjRight ok))
end Mixed
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
