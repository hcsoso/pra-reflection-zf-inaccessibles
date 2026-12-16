import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealProject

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
namespace Ledger
variable {labels next flag mark : Term n}

namespace Seal.Match
open Support.Check.Origin (insMatrix label)

variable {tape bound e ps : Term n}

def index (u j : Term n) := Travel.stamp (Env.get (fst u) j)
def sourceCode (labels u j : Term n) := lhs (Env.get labels (index u j))
def arguments (labels u j : Term n) := rhs (Env.get labels (index u j))

def atPage (labels N u i j w f : Term n) :=
  let k := index u j
  let c := sourceCode labels u j
  let ps := arguments labels u j
  Formula.conj (Travel.slot (fst u) j (Support.point N j k .zero))
    (.conj (Travel.slot labels k (label c ps))
      (.conj (validAt (width u) i)
        (.conj (mem (pastDown u) (pair i j))
          (.conj (Env.live j ps)
            (.conj (.eq f (insMatrix c))
              (.conj (.eq (Env.obj w) (push i (push j ps))) (.eq (Env.nums w) .zero)))))))

def dataEq (hit : Proof Δ (Travel.slot labels k (label c ps))) :
    Proof Δ (.eq (tl (Env.get labels k)) (pair c ps)) :=
  (tailEqOf (Inputs.value hit)).eqTrans (tailEq _ _)

def atKey (pivot : Proof Δ (Travel.slot (fst u) j (Support.point N j k .zero))) :
    Proof Δ (.eq (index u j) k) :=
  (mapOne .leftCode (mapOne .rightCode (Inputs.value pivot))).eqTrans (stampAt _ _ _)

def relabel (eq : Proof Δ (.eq (index u j) k)) (hit : Proof Δ (Travel.slot labels k (label c ps))) :
    Proof Δ (Travel.slot labels (index u j) (label c ps)) :=
  (mapTwo Lists.lookup (.refl _) eq).eqTrans hit

def write (pivot : Proof Δ (Travel.slot (fst u) j (Support.point N j k .zero)))
    (hit : Proof Δ (Travel.slot labels k (label c ps)))
    (inside : Proof Δ (validAt (width u) i)) (down : Proof Δ (mem (pastDown u) (pair i j)))
    (early : Proof Δ (Env.live j ps)) (formula : Proof Δ (.eq f (insMatrix c)))
    (obj : Proof Δ (.eq (Env.obj w) (push i (push j ps)))) (nums : Proof Δ (.eq (Env.nums w) .zero)) :
    Proof Δ (atPage labels N u i j w f) := by
  have eq := atKey pivot
  have loc := relabel eq hit
  have data := dataEq loc
  have C := (Annotation.head data).symmEq
  have P := (Annotation.tail data).symmEq
  have fresh := mapTwo .pairCode (Proof.refl (Δ := Δ) (.zero : Term n))
    (mapTwo .pairCode eq.symmEq (Proof.refl (pair N (indices j))))
  have tag := mapTwo .nodeCode (Proof.refl (Term.numeral (n := n) 1)) (mapTwo .pairCode C P)
  exact .conjIntro (pivot.eqTrans (mapOne .succ fresh))
    (.conjIntro (loc.eqTrans (mapOne .succ tag))
      (.conjIntro inside (.conjIntro down (.conjIntro
        (replaceBound (.refl _) (mapOne .succ (Env.peakMap P)) early)
        (.conjIntro (formula.eqTrans (mapOne _ C))
          (.conjIntro (obj.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) P))) nums))))))

end Seal.Match
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
