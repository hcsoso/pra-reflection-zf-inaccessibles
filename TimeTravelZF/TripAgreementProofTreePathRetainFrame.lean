import TimeTravelZF.TripAgreementProofTreePathRetainTest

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

structure Frame (rev : Bool) (op : Program 2) (Δ : List (Formula n))
    (H r d i N p s log key t v f x c h m y g : Term n) where
  ih : Proof Δ (below (test rev op) H (context N p s log key r) (addr H d i))
  eq : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))
  fits : Proof Δ (allowed H d i c)

def readAt (H d i r j : Term n) := lookup branch assemble j (addr H d i) r

def input (rev : Bool) (op : Program 2) (N p s log t v f x c h y g : Term n) :=
  Formula.conj (direction rev op t h v f y g) (valid N p s log y g x c)

def smallerChildren (old : Proof Δ (valid N p s log y g x c)) :
    Proof Δ (.conj (Internal.lower c (.unary .succ (lhs c)))
      (Internal.lower c (.unary .succ (rhs c)))) := by
  have e := Proof.conjLeft old
  exact .conjIntro (replaceBound e.symmEq (.refl _) (leftSmaller _ _ _))
    (replaceBound e.symmEq (.refl _) (rightSmaller _ _ _))

variable (F : Frame rev op Δ H r d i N p s log key t v f x c h m y g)
include F

def Frame.under (A : Formula n) : Frame rev op (A :: Δ) H r d i N p s log key t v f x c h m y g :=
  ⟨PRA.under A F.ih,PRA.under A F.eq,PRA.under A F.fits⟩

def Frame.recode (ef : Proof Δ (.eq f a)) (eg : Proof Δ (.eq g b)) :
    Frame rev op Δ H r d i N p s log key t v a x c h m y b :=
  ⟨F.ih,F.eq.eqTrans (relabelPack ef eg _ _ _ _ _ _ _),F.fits⟩

def Frame.child {v₁ f₁ x₁ c₁ h₁ m₁ y₁ g₁ : Term n}
    (lt : Proof Δ (Internal.lower c (.unary .succ c₁))) (bit : Proof Δ (Internal.lower .one j))
    (e : Proof Δ (.eq (request branch (push j i) r) (pack t v₁ f₁ x₁ c₁ h₁ m₁ y₁ g₁)))
    (dir : Proof Δ (direction rev op t h₁ v₁ f₁ y₁ g₁))
    (old : Proof Δ (valid N p s log y₁ g₁ x₁ c₁)) :
    Proof Δ (valid N p s log v₁ f₁ x₁ (readAt H d i r j)) := by
  have law := extract (childQuery F.ih F.fits lt bit) e
  exact changeCert (readChild branch assemble r F.fits lt bit)
    (.impElim (.impElim (.impElim law (down F.fits lt bit)) dir) old)

def Frame.finish (kids : Proof Δ (children f (readAt H d i r .zero) (readAt H d i r .one) a b))
    (ok : Proof Δ (valid N p s log v f x (node (header f x v (pointer c)) a b))) :
    Proof Δ (valid N p s log v f x (output H d i r)) :=
  changeCert ((runEq branch assemble i d H r).eqTrans (deliver F.eq kids)) ok

end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
