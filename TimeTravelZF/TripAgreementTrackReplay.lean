import TimeTravelZF.TripAgreementTrackCaller

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Track
open Inputs Inputs.Archive Inputs.Archive.Links Inputs.Archive.Links.Cert
open Inputs.Archive.Links.Cert.Vault.Special
open Inputs.Archive.Links.Cert.Vault.Special.Support (clock)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check (header)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check.Origin
open Funding (required)
variable {log book vault shelf labels key : Term n}


def drawCaller (a b : Term n) (ok : Proof Δ (caller N p s log f x t r w m g y q)) :
    Proof Δ (caller N p (output N s a (.unary .succ b)) log f x t r w m g y q) := by
  have A := Proof.conjRight ok
  have B := Proof.conjRight A
  exact .conjIntro (draw a b (.conjLeft ok)) (.conjIntro (.conjLeft A)
    (.conjIntro (.conjLeft B) (ObjectWalk.Relabel.drawValid _ _ _ (.conjRight B))))

def extendCaller (a : Term n) (ok : Proof Δ (caller N p s log f x t r w m g y q)) :
    Proof Δ (caller N p s (snoc log a) f x t r w m g y q) :=
  .conjIntro (append a (.conjLeft ok)) (.conjRight ok)

def copyCaller (ok : Proof Δ (caller N p s log h x t r w m g k q))
    (call : Proof Δ (Mixed.useAt N p s y z j a d u v key f l))
    (sub : Proof Δ (Internal.lower (Denials.rank f) (required h))) :
    Proof Δ (caller N p (result s a d u v j z) log h (sent j x) (moved a u t)
      r w (shift m (width u)) g k (shift q (width u))) := by
  have A := Proof.conjRight ok
  have B := Proof.conjRight A
  exact .conjIntro (move (.conjLeft ok) call sub) (.conjIntro (.conjLeft A)
    (.conjIntro (.conjLeft B) (ObjectWalk.Joint.copy _ _ _ _ _ _ (.conjRight B))))

def liftedReturn (state : State Δ N p s book log vault shelf labels)
    (zero : Proof Δ (.eq (Annotation.left t) .zero))
    (ok : Proof Δ (holds N p s log h x t r w (Env.obj w))) (b : Term n)
    (call : Proof Δ (Mixed.useAt N p s y z j a d u v key f l))
    (sub : Proof Δ (Internal.lower (Denials.rank f) (required h))) :
    let out := result s a d u v j z
    let note := moved a u t
    Proof Δ (ObjectWalk.Joint.valid h (.unary Commute.targetLift h) (Mixed.boardFor out note) (Env.obj w)
      (shift (shift (push b (Env.obj w)) (width u)) (width (Annotation.page note)))) :=
  callerReturn (copyCaller (lift b (start state zero ok)) call sub)
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
