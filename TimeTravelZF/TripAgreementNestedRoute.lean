import TimeTravelZF.TripAgreementNestedReturn

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk.Nested
open Occurrence Inputs

open Archive.Links Archive.Links.Cert Annotation
open Archive.Links.Cert.Vault.Special.Mixed (ticket boardFor)

def route (s t h x m y f g : Term n) :=
  Formula.conj (ready s (Annotation.page t) (keyData t) (Annotation.pivot t) h x m)
    (Joint.valid f g s m y)

theorem freeRoute (s t h x m y f g : Term n) : QuantifierFree (route s t h x m y f g) := by
  repeat' first | apply QuantifierFree.conj | exact .eq _ _

def start (old : Proof Δ (Mixed.ready s t h x m)) (ok : Proof Δ (Joint.valid f g s m y)) :
    Proof Δ (route s t h x m y f g) :=
  .conjIntro (beginAt old) ok

def both (old : Proof Δ (route s t h x m y (joinCode 9 a b) (joinCode 9 c d))) :
    Proof Δ (.conj (route s t h x m y a c) (route s t h x m y b d)) := by
  have parts := Joint.both (Proof.conjRight old)
  exact .conjIntro (.conjIntro (.conjLeft old) (.conjLeft parts))
    (.conjIntro (.conjLeft old) (.conjRight parts))

def number (old : Proof Δ (route s t h x m y (tagTerm 11 f) (tagTerm 11 g))) :
    Proof Δ (route s t h x m y f g) :=
  .conjIntro (.conjLeft old) (Joint.number (.conjRight old))

def shiftedWitness (ok : Proof Δ (ticket N p s l r t))
    (shape : Proof Δ (.eq q (tagTerm 3 (pair (lhs q) (rhs q))))) :
    Proof Δ (.eq (lhs (sent (origin t) q)) (plus (width (Annotation.page t)) (lhs q))) := by
  have eq := (mapTwo sendCode shape (.refl (.unary .succ (origin t)))).eqTrans (Multi.sendObj _ _ _)
  have e := (mapOne .rightCode (mapOne .pred eq)).eqTrans (tailEq _ _)
  exact ((mapOne .leftCode e).eqTrans (pairFields.left _ _)).eqTrans
    (mapTwo .add (Proof.conjLeft (Proof.conjRight ok)).symmEq (.refl _))

/-- The witness is read from the payload actually sent. It need not
have existed when the receiver saved the page. -/
def object (old : Proof Δ (route s t h x m y (tagTerm 10 f) (tagTerm 10 g)))
    (ok : Proof Δ (ticket N p s l r t))
    (shape : Proof Δ (.eq q (tagTerm 3 (pair (lhs q) (rhs q)))))
    (self : Proof Δ (agrees s (lhs q) (lhs q))) :
    let out := sent (origin t) q
    Proof Δ (.conj (.eq (sent (origin t) (rhs q)) (rhs out))
      (route s t (push .zero h) (push (lhs out) x) (push (lhs q) m) (push (lhs q) y) f g)) := by
  have e := shiftedWitness ok shape
  have A := Proof.conjLeft old
  refine .conjIntro (.conjRight (Transport.objectSent _ shape))
    (.conjIntro (.conjIntro (Inputs.extend (.conjLeft A) (encode ?_)) ?_)
      (Joint.enter (.conjRight old) self))
  · exact .impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ e)))
  · exact (Joint.maskPush _ _).eqTrans ((mapTwo .nodeCode (.refl _) (.conjRight A)).eqTrans
      (Joint.maskPush _ _).symmEq)

def denial (old : Proof Δ (route s t h x m y (tagTerm 8 f) (tagTerm 8 g)))
    (arg : Proof Δ (Joint.valid l g s w y)) :
    Proof Δ (Joint.valid l f (boardFor s t) (shift w (width (Annotation.page t))) x) :=
  atDenial _ _ _ (.conjLeft old) (Joint.neg (.conjRight old)) arg
end ObjectWalk.Nested

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
