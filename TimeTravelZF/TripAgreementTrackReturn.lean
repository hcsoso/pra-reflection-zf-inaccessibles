import TimeTravelZF.TripAgreementTrackBirth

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



def recoveredRows (ok : Proof Δ (holds N p s log f x t r w m)) :
    Proof Δ (Rows.onNote s t (Env.obj w) (Env.obj (Annotation.frame t)) m) := by
  have D := read ok
  have h := Proof.conjLeft (Proof.conjLeft D.rows)
  have e := mapOne .leftCode (mapOne bindings D.frame)
  have len := (mapOne Lists.size e).eqTrans (Proof.conjLeft h)
  refine .conjIntro len (.conjIntro (.conjLeft (.conjRight h)) ?_)
  exact (mapTwo (Inputs.check (Inputs.inspect (Rows.test true))) (.refl _)
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) (mapTwo .pairCode e (.refl _))))).eqTrans
      (.conjRight (.conjRight h))

def restore (state : State Δ N p s book log vault shelf labels)
    (zero : Proof Δ (.eq (Annotation.left t) .zero))
    (ok : Proof Δ (holds N p s log f x t r w m)) :
    Proof Δ (ObjectWalk.Joint.valid f f (Mixed.boardFor s t) (Env.obj w) (shift m (width (Annotation.page t)))) := by
  have D := read ok
  have e := mapOne .leftCode (mapOne bindings D.frame)
  have src := ObjectWalk.Scoped.archived state D.acc.index zero (recoveredRows ok)
  have body := ObjectWalk.Scoped.equality D.source.symmEq src
  exact .conjIntro (ObjectWalk.Pass.bindings e.symmEq (.refl _) (.conjLeft body))
    (ObjectWalk.Pass.bindings (mapTwo (Lists.transform (.proj 1)) e.symmEq (.refl .one))
      (.refl _) (.conjRight body))

def copiedReturn (state : State Δ N p s book log vault shelf labels)
    (zero : Proof Δ (.eq (Annotation.left t) .zero))
    (ok : Proof Δ (holds N p s log h x t r w m))
    (call : Proof Δ (Mixed.useAt N p s y z j a d u v key f l))
    (sub : Proof Δ (Internal.lower (Denials.rank f) (required h))) :
    let out := result s a d u v j z
    let note := moved a u t
    Proof Δ (ObjectWalk.Joint.valid h h (Mixed.boardFor out note) (Env.obj w)
      (shift (shift m (width u)) (width (Annotation.page note)))) :=
  restore (state.trip a d u v j z) ((Proof.conjLeft (header
    (plus (width u) (Annotation.keyDot t)) (plus (width u) (Annotation.markDot t))
    (Annotation.origin t) (copy (Annotation.keyData t) (width u) (cap a))
    (copy (Annotation.markData t) (width u) (cap a)) (Annotation.page t) (Annotation.pivot t)
    (Annotation.counter t) (Annotation.left t) (Annotation.frame t) (Annotation.deps t))).eqTrans zero)
    (move ok call sub)
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
