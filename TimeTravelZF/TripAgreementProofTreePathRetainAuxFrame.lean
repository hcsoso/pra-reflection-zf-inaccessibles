import TimeTravelZF.TripAgreementProofTreePathRetainAuxTest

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

namespace Retain

open RebuildRows
variable {key H out : Term n} {rev : Bool} {op : Program 2}

namespace AuxCheck
variable {D : Check}
structure Frame (D : Check) (rev : Bool) (op : Program 2) (Δ : List (Formula n))
    (H r d i N p s log key t v f x c h m y g : Term n) where
  policy : Check.Preserved D
  ih : Proof Δ (below (test D rev op) H (context N p s log key r) (addr H d i))
  eq : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))
  fits : Proof Δ (allowed H d i c)

variable (F : Frame D rev op Δ H r d i N p s log key t v f x c h m y g)
include F

def Frame.under (A : Formula n) : Frame D rev op (A :: Δ) H r d i N p s log key t v f x c h m y g :=
  ⟨F.policy,PRA.under A F.ih,PRA.under A F.eq,PRA.under A F.fits⟩

def Frame.recode (ef : Proof Δ (.eq f a)) (eg : Proof Δ (.eq g b)) :
    Frame D rev op Δ H r d i N p s log key t v a x c h m y b :=
  ⟨F.policy,F.ih,F.eq.eqTrans (relabelPack ef eg _ _ _ _ _ _ _),F.fits⟩

def Frame.child {v₁ f₁ x₁ c₁ h₁ m₁ y₁ g₁ : Term n}
    (lt : Proof Δ (Internal.lower c (.unary .succ c₁))) (bit : Proof Δ (Internal.lower .one j))
    (e : Proof Δ (.eq (request branch (push j i) r) (pack t v₁ f₁ x₁ c₁ h₁ m₁ y₁ g₁)))
    (dir : Proof Δ (direction rev op t h₁ v₁ f₁ y₁ g₁))
    (old : Proof Δ (valid N p s log y₁ g₁ x₁ c₁)) (chk : Proof Δ (D.ok key s c₁)) :
    Proof Δ (D.ok key s (readAt H d i r j)) := by
  have law := extract (childQuery F.ih F.fits lt bit) e
  exact Check.change (readChild branch assemble r F.fits lt bit)
    (.impElim (.impElim (.impElim (.impElim law (down F.fits lt bit)) dir) old) chk)

def Frame.finish (kids : Proof Δ (children f (readAt H d i r .zero) (readAt H d i r .one) a b))
    (ok : Proof Δ (D.ok key s (node (header f x v (pointer c)) a b))) :
    Proof Δ (D.ok key s (output H d i r)) :=
  Check.change ((runEq branch assemble i d H r).eqTrans (deliver F.eq kids)) ok


end AuxCheck

end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
