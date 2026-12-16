import TimeTravelZF.TripAgreementProofTreeDepthBank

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
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}

namespace Bank

/-- The incoming page has the same dot and downward projections
regardless of the surrounding archive. -/
def downEq (s u : Term n) : Proof Δ (.eq (Birth.below (view s u)) (pastDown u)) :=
  mapOne .rightCode (mapOne .leftCode (mapOne .rightCode (pairFields.right _ _)))

def project (ds : Proof Δ (.eq (dots t) (dots s)))
    (dn : Proof Δ (.eq (Birth.below t) (Birth.below s))) (h : Proof Δ (above s i j)) :
    Proof Δ (above t i j) :=
  certify (transferEdge ds dn (.conjLeft h))
    ((mapTwo Lists.lookup ds (.refl _)).eqTrans (.conjLeft (.conjRight h))) (.conjRight (.conjRight h))

def thaw (a d v k z : Term n) (h : Proof Δ (above (view s u) i j)) :
    Proof Δ (above (result s a d u v k z) i j) := by
  have old := Proof.conjLeft h
  have ds := Archive.points (Δ := Δ) s u
  have len := mapOne Lists.size ds
  have l := oldBound s (replaceBound len (.refl _) (Proof.conjLeft old))
  have r := oldBound s (replaceBound len (.refl _) (Proof.conjLeft (Proof.conjRight old)))
  have hit := changeMem (downEq s u).symmEq (Proof.conjRight (Proof.conjRight old))
  have e := (countTrip (Δ := Δ) s a d u v k z).symmEq
  refine certify (.conjIntro (replaceBound e (.refl _) l)
    (.conjIntro (replaceBound e (.refl _) r)
      (pasteEdge a d v k l r (catLeft _ (catLeft _ hit))))) ?_ (.conjRight (.conjRight h))
  exact (mapTwo Lists.lookup (resultDots _ _ _ _ _ _ _) (.refl _)).eqTrans
    (Birth.old _ ((mapTwo Lists.lookup ds.symmEq (.refl _)).eqTrans (.conjLeft (.conjRight h))))

def save (N g out : Term n) (h : Proof Δ (above s i j)) :
    Proof Δ (above (view out (Exit.page N s g)) i j) := by
  let x := index s g
  let k := Birth.lengthTwo (n := n) .zero
  have mid := growIns.edges k (beginIns N s x k)
    (transferEdge (prepareDots N s x k) (prepareDown N s x k) (Proof.conjLeft h))
  have a := growIns.points k (beginIns N s x k)
    ((mapTwo Lists.lookup (prepareDots N s x k) (.refl _)).eqTrans (Proof.conjLeft (Proof.conjRight h)))
  have start := certify (growLoop.edges .zero (loopZero N (Birth.mid N s x k)) mid)
    (growLoop.points .zero (loopZero N (Birth.mid N s x k)) a) (Proof.conjRight (Proof.conjRight h))
  exact project (s := Birth.roof N (Exit.start N s g)) (Archive.points _ _) (downEq _ _)
    (preserve N start)
end Bank

structure Extension (s t : Term n) where
  room : ∀ {Γ : List (Formula n)}, Proof Γ (Internal.lower (count t) (count s))
  roof : ∀ {Γ : List (Formula n)} {i j : Term n}, Proof Γ (Bank.above s i j) → Proof Γ (Bank.above t i j)

namespace Extension
def draw (N s x k : Term n) : Extension s (output N s x k) :=
  ⟨extendBound (fitOfGap (outputCount _ _ _ _).symmEq) (fitOfGap (.refl _)),fun h => Bank.draw _ _ _ h⟩

def same (s t u : Term n) : Extension (view s u) (view t u) :=
  ⟨replaceBound (mapOne Lists.size ((Archive.points s u).eqTrans (Archive.points t u).symmEq))
    (.refl _) (withinSelf _), fun h => Bank.project
      ((Archive.points t u).eqTrans (Archive.points s u).symmEq)
      ((Bank.downEq t u).eqTrans (Bank.downEq s u).symmEq) h⟩

def thaw (s a d u v j z : Term n) : Extension (view s u) (result s a d u v j z) :=
  ⟨replaceBound (.refl _) (mapOne Lists.size (Archive.points s u).symmEq)
    (fitOfGap (countTrip _ _ _ _ _ _ _).symmEq),fun h => Bank.thaw _ _ _ _ _ h⟩

def save (N s g out : Term n) : Extension s (view out (Exit.page N s g)) := by
  refine ⟨?_,fun h => Bank.save N g out h⟩
  intro Γ
  have e := (mapOne Lists.size (Archive.points (Δ := Γ) out (Exit.page N s g))).eqTrans
    (countNext N (Exit.start N s g) .zero)
  exact replaceBound e.symmEq (.refl _) (withinNext (fitOfGap (Exit.startEq N s g).symmEq))

def bank (E : Extension s t) (ok : Proof Δ (Bank.safe s x)) : Proof Δ (Bank.safe t x) :=
  .conjIntro (.conjLeft ok) (.conjIntro (E.roof (.conjLeft (.conjRight ok)))
    (extendBound E.room (.conjRight (.conjRight ok))))

def slots (E : Extension s t) (ok : Proof Δ (Row.slots (count s) x)) :
    Proof Δ (Row.slots (count t) x) :=
  .conjIntro (.conjLeft ok) (Env.enlarge (.conjRight ok) E.room)
end Extension
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
