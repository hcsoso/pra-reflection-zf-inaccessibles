import TimeTravelZF.TripAgreementProofTreePathCopyTest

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
namespace Path
open PairRange
namespace Copy
open Cert (sent)
open Cert.Vault.Special
open Annotation (origin)
variable {key H out : Term n}

/-- The table contains the checked queries at smaller addresses.
The head request fixes the parameters for this occurrence. -/
structure Frame (Δ : List (Formula n)) (H r d i N p s log key t v f x c h m y g : Term n) where
  ih : Proof Δ (below test H (context N p s log key r) (addr H d i))
  eq : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))
  fits : Proof Δ (allowed H d i c)
  auth : Proof Δ (authorized N p s key t)

def readAt (H d i r j : Term n) := lookup branch assemble j (addr H d i) r

variable (F : Frame Δ H r d i N p s log key t v f x c h m y g)
include F

def Frame.under (A : Formula n) : Frame (A :: Δ) H r d i N p s log key t v f x c h m y g :=
  ⟨PRA.under A F.ih,PRA.under A F.eq,PRA.under A F.fits,PRA.under A F.auth⟩

def Frame.recode (ef : Proof Δ (.eq f a)) (eg : Proof Δ (.eq g b)) :
    Frame Δ H r d i N p s log key t v a x c h m y b :=
  ⟨F.ih,F.eq.eqTrans (relabelPack ef eg _ _ _ _ _ _ _),F.fits,F.auth⟩

def Frame.child {v₁ f₁ x₁ c₁ h₁ m₁ y₁ g₁ : Term n}
    (lt : Proof Δ (Internal.lower c (.unary .succ c₁))) (bit : Proof Δ (Internal.lower .one j))
    (e : Proof Δ (.eq (request branch (push j i) r) (pack t v₁ f₁ x₁ c₁ h₁ m₁ y₁ g₁)))
    (old : Proof Δ (invariantAt N p s log key t h₁ v₁ m₁ y₁ f₁ g₁ x₁ c₁)) :
    Proof Δ (certified N p s log t v₁ f₁ x₁ c₁ (readAt H d i r j)) := by
  have q := childQuery F.ih F.fits lt bit
  have law := extract q e
  exact changeOutput (readChild branch assemble r F.fits lt bit)
    (.impElim (.impElim (.impElim law (down F.fits lt bit)) F.auth) old)

def Frame.finish (kids : Proof Δ (children f (readAt H d i r .zero) (readAt H d i r .one) a b))
    (ok : Proof Δ (certified N p s log t v f x c (outputNode t v f x c a b))) :
    Proof Δ (certified N p s log t v f x c (output H d i r)) :=
  changeOutput ((runEq branch assemble i d H r).eqTrans (deliverEq F.eq kids)) ok

omit F in
def smallerChildren (old : Proof Δ (invariantAt N p s log key t h v m y f g x c)) :
    Proof Δ (.conj (Internal.lower c (.unary .succ (lhs c)))
      (Internal.lower c (.unary .succ (rhs c)))) := by
  have shape := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft old))
  exact .conjIntro (replaceBound shape.symmEq (.refl _) (leftSmaller _ _ _))
    (replaceBound shape.symmEq (.refl _) (rightSmaller _ _ _))
end Copy
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
