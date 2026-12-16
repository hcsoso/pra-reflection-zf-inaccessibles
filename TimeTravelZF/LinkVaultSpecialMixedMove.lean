import TimeTravelZF.LinkVaultSpecialMixedTicket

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
namespace Mixed
variable {gate : Program 1} {zs shelf : Term n}
def transfer (arg : Proof Δ (useAt N p s i m k b c past orig pc h r))
    (call : Proof Δ (useAt N p s y z j a d u v key f l))
    (sub : Proof Δ (Internal.lower (Denials.rank f) (required h))) :
    Proof Δ (useAt N p (result s a d u v j z) (plus (width u) i) (plus (width u) m) k
      (copy b (width u) (cap a)) (copy c (width u) (cap a)) past orig pc h r) := by
  have caller := Denials.unpack (Proof.conjLeft (Proof.conjRight (Proof.conjRight call)))
  exact .conjIntro (.conjLeft arg) (.conjIntro (.conjLeft (.conjRight arg))
    (Denials.carry _ _ _ _ _ (.conjLeft (.conjRight (.conjRight arg)))
      (extendBound caller.creditBound (incBound sub))))

def changePayload (e : Proof Δ (.eq x y)) (old : Proof Δ (ticket N p s f y t)) :
    Proof Δ (ticket N p s f x t) :=
  .conjIntro (e.eqTrans (.conjLeft old)) (.conjRight old)

def carryTicket (call : Proof Δ (useAt N p s y z j a d u v key f l))
    (arg : Proof Δ (ticket N p s h x t))
    (sub : Proof Δ (Internal.lower (Denials.rank f) (required h))) :
    Proof Δ (ticket N p (result s a d u v j z) h (sent j x) (moved a u t)) := by
  have next := transfer (Proof.conjRight arg) call sub
  have data := (mapTwo sendCode (Proof.conjLeft arg) (Proof.conjLeft call).symmEq).eqTrans
    (Env.sendSaved _ _ _ _ _)
  exact changePayload data (construct (Annotation.frame t) (Annotation.deps t) next)

def oldTicket (old : Proof Δ (Annotation.claim N p s f x t))
    (nz : Proof Δ (nonzeroTerm (Annotation.left t))) :
    Proof Δ (ticket N p s f x t) := by
  have recd := Proof.conjLeft (Proof.conjRight old)
  have br := destLive (counter t) (Annotation.frame t) nz
  have eq := mapTwo .nodeCode (Proof.refl (.numeral 6))
    (mapTwo .pairCode (.refl (keyDot t)) (mapTwo .pairCode (.refl (markDot t))
      (mapTwo .pairCode br (.refl (Annotation.deps t)))))
  exact .conjIntro ((Proof.conjLeft old).eqTrans eq.symmEq)
    (.conjIntro (.conjLeft recd) (.conjIntro (.impIntro (PRA.under _ recd))
      (.conjRight (.conjRight old))))
end Mixed
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
