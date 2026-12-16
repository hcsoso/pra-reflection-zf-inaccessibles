import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealWidthEnd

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
def transferPaid (arg : Proof Δ (useAt N p s i m k b c past orig pc h r))
    (funds : Proof Δ (Internal.lower (credit a) (required f)))
    (sub : Proof Δ (Internal.lower (Denials.rank f) (required h))) :
    Proof Δ (useAt N p (result s a d u v j z) (plus (width u) i) (plus (width u) m) k
      (copy b (width u) (cap a)) (copy c (width u) (cap a)) past orig pc h r) := by
  exact .conjIntro (.conjLeft arg) (.conjIntro (.conjLeft (.conjRight arg))
    (Denials.carry _ _ _ _ _ (.conjLeft (.conjRight (.conjRight arg)))
      (extendBound funds (incBound sub))))

def ticketPaid (funds : Proof Δ (Internal.lower (credit a) (required f)))
    (arg : Proof Δ (ticket N p s h x t))
    (sub : Proof Δ (Internal.lower (Denials.rank f) (required h))) :
    Proof Δ (ticket N p (result s a d u v j z) h (.binary sendCode x (width u)) (moved a u t)) := by
  have next := transferPaid (d := d) (j := j) (u := u) (v := v) (z := z) (Proof.conjRight arg) funds sub
  have data := (mapTwo sendCode (Proof.conjLeft arg) (.refl (width u))).eqTrans
    (Env.sendSaved _ _ _ _ _)
  exact changePayload data (construct (Annotation.frame t) (Annotation.deps t) next)

def Access.movePaid (ok : Access Δ N p s log h x t r)
    (funds : Proof Δ (Internal.lower (credit a) (required f)))
    (sub : Proof Δ (Internal.lower (Denials.rank f) (required h))) :
    Access Δ N p (result s a d u v j z) log h (.binary sendCode x (width u)) (moved a u t) r := by
  have hit := ok.index
  exact ⟨ticketPaid funds ok.value sub,.conjIntro (.conjLeft hit) (.conjIntro
    ((Proof.conjLeft (Proof.conjRight hit)).eqTrans (mapOne .succ (movedEq _ _ _ _).symmEq))
    (.conjRight (.conjRight hit)))⟩

end Mixed
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal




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

def movePaid (ok : Proof Δ (holds N p s log h x t r w m))
    (funds : Proof Δ (Internal.lower (credit a) (required f)))
    (sub : Proof Δ (Internal.lower (Denials.rank f) (required h))) :
    Proof Δ (holds N p (result s a d u v j z) log h (.binary sendCode x (width u)) (moved a u t) r w (shift m (width u))) := by
  have D := read ok
  have e := header (Δ := Δ) (plus (width u) (Annotation.keyDot t)) (plus (width u) (Annotation.markDot t))
    (Annotation.origin t) (copy (Annotation.keyData t) (width u) (cap a))
    (copy (Annotation.markData t) (width u) (cap a)) (Annotation.page t) (Annotation.pivot t)
    (Annotation.counter t) (Annotation.left t) (Annotation.frame t) (Annotation.deps t)
  exact pack ⟨D.acc.movePaid funds sub,D.source,
    (Proof.conjRight e).eqTrans D.frame,ObjectWalk.Mixed.copied _ _ _ _ _ _ D.rows⟩
def callerPaid (ok : Proof Δ (caller N p s log h x t r w m g k q))
    (funds : Proof Δ (Internal.lower (credit a) (required f)))
    (sub : Proof Δ (Internal.lower (Denials.rank f) (required h))) :
    Proof Δ (caller N p (result s a d u v j z) log h (.binary sendCode x (width u)) (moved a u t)
      r w (shift m (width u)) g k (shift q (width u))) := by
  have A := Proof.conjRight ok
  have B := Proof.conjRight A
  exact .conjIntro (movePaid (.conjLeft ok) funds sub) (.conjIntro (.conjLeft A)
    (.conjIntro (.conjLeft B) (ObjectWalk.Joint.copy _ _ _ _ _ _ (.conjRight B))))

open Exit Reindex Lowering Placement Funding Annotation
namespace Batch
variable {ctx xs ann refs ms tag : Term n}

def entryPaid (old : Proof Δ (entryAt N p s log k q g x t r m))
    (funds : Proof Δ (Internal.lower (credit a) (required f)))
    (bound : Proof Δ (Internal.lower (Denials.rank f) (Denials.rank g))) :
    Proof Δ (entryAt N p (result s a d u v j z) log k (shift q (width u)) g
      (.binary sendCode x (width u)) (moved a u t) r (shift m (width u))) := by
  have e := movedHeader (Δ := Δ) a u t
  let P := Formula.eq (hd g) (.numeral 8)
  have tagG : Proof (P :: Δ) P := assumeEq
  have C := Proof.impElim (PRA.under P old) tagG
  have paid := payment (PRA.under P bound) tagG (Proof.conjLeft (Proof.conjRight C))
  refine transfer (.refl _) (Proof.conjRight e).symmEq (.refl _) (.impIntro ?_)
  exact callerPaid C (PRA.under P funds) paid
end Batch
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
