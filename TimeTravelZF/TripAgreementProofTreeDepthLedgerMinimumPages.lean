import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumResponse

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

namespace Minimum

/-- Reading a prefix of the roof run leaves exactly the remaining roof births. -/
def loopAdd (N s j k : Term n) :
    Proof Δ (.eq (loop N s (plus j k)) (loop N (loop N s j) k)) := by
  let a := loop (rise N) (rise s) (plus (rise j) (.var 0))
  let b := loop (rise N) (loop (rise N) (rise s) (rise j)) (.var 0)
  have e : Proof Δ ((Formula.eq a b).instantiate k) := by
    refine eqInd a b k ?_ ?_
    · simp only [a,b,loop,plus,Formula.instantiate,Formula.subst,Term.subst_ternary,
        Term.subst_binary,dropRise,Term.subst,Fin.cases_zero]
      exact (mapThree Draw.roofRun (addZero j) (.refl s) (.refl N)).eqTrans (loopZero _ _).symmEq
    · simp only [a,b,loop,plus,atSuccessor,Formula.subst,Term.subst_ternary,
        Term.subst_binary,stepRise,Term.subst,Fin.cases_zero]
      exact (mapThree Draw.roofRun (addSucc (rise j) (.var 0)) (.refl (rise s)) (.refl (rise N))).eqTrans
        ((loopNext _ _ _).eqTrans ((mapThree Program.birth (.refl _) assumeEq (.refl _)).eqTrans
          (loopNext _ _ _).symmEq))
  simpa only [a,b,loop,plus,Formula.instantiate,Formula.subst,Term.subst_ternary,
    Term.subst_binary,dropRise,Term.subst,Fin.cases_zero] using e

def splitLoop (N s : Term n) (le : Proof Δ (Internal.lower k j)) :
    Proof Δ (.eq (loop N s k) (loop N (loop N s j) (.binary .sub k j))) :=
  (mapThree Draw.roofRun le.symmEq (.refl _) (.refl _)).eqTrans (loopAdd _ _ _ _)

def keepPoint (le : Proof Δ (Internal.lower k j)) (h : Proof Δ (Travel.slot (dots (loop N s j)) i x)) :
    Proof Δ (Travel.slot (dots (loop N s k)) i x) :=
  (mapTwo Lists.lookup (mapOne .leftCode (mapOne .rightCode (splitLoop N s le))) (.refl _)).eqTrans
    (growLoop.points _ (loopZero _ _) h)

def keepPage (le : Proof Δ (Internal.lower k j)) (h : Proof Δ (Travel.slot (fst (loop N s j)) i x)) :
    Proof Δ (Travel.slot (fst (loop N s k)) i x) :=
  (mapTwo Lists.lookup (mapOne .leftCode (splitLoop N s le)) (.refl _)).eqTrans
    (growLoop.pages _ (loopZero _ _) h)

def layer (N s i : Term n) := loop N s i
def pageAt (N s i : Term n) := snd (Birth.roof N (layer N s i))
def originAt (N s i : Term n) := count (layer N s i)

def pageWidth (N s i : Term n) :
    Proof Δ (.eq (width (pageAt N s i)) (.unary .succ (originAt N s i))) :=
  countNext _ _ _

def reserveAt (N s : Term n) (le : Proof Δ (Internal.lower k (lengthTwo i))) :
    let a := layer N s i
    let j := count a
    Reserve Δ N (loop N s k) j (.unary .succ j) j (fresh N a) (Birth.mark N a)
      (pageAt N s i) (fresh N a) N := by
  have old := afterLoop (Δ := Δ) N s i
  exact ⟨⟨keepPoint le old.live.key,keepPoint le old.live.mark,old.live.shape⟩,
    keepPage le old.page,old.origin,old.full,old.creditBound⟩

def liveAt (s : Term n) (le : Proof Δ (Internal.lower k (lengthTwo i)))
    (funds : Proof Δ (Internal.lower N (Funding.required f)))
    (diag : Diagonal Δ (loop N s k)) :
    let a := layer N s i
    let j := count a
    Proof Δ (Denials.live N (loop N s k) j (.unary .succ j) j (fresh N a) (Birth.mark N a)
      (pageAt N s i) (fresh N a) f) := by
  have old := reserveAt N s le
  have self := diag (Grid.inside old.live.key)
  exact .conjIntro (Denials.pack ⟨old.live,old.page,old.origin,old.full,extendBound old.creditBound funds⟩)
    (.conjLeft (.conjRight (.conjRight self)))
end Minimum

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
