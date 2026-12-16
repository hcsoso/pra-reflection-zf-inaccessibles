import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumArchives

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

namespace Minimum.Build
def archivePrefix (A : F) (a N p b out d w k j : Term n) :=
  Formula.imp (Internal.lower (.unary .succ k) j) (verified A a N p b out d w j)

theorem freeArchivePrefix (A : F) (a N p b out d w k j : Term n) :
    QuantifierFree (archivePrefix A a N p b out d w k j) :=
  by repeat' first | apply QuantifierFree.imp | apply QuantifierFree.conj | exact .eq _ _

def advanceArchive (A : F)
    (budget : Proof Δ (funds A N s w))
    (ih : Proof Δ (archivePrefix A a N p (mid N s x (lengthTwo k)) (post N s x k) d w k j)) :
    Proof Δ (archivePrefix A a N p (mid N s x (lengthTwo k)) (post N s x k) d w k (.unary .succ j)) := by
  refine .impIntro ?_
  have lt := branchAssumption (Δ := Δ) (Internal.lower (.unary .succ k) (.unary .succ j))
  exact advanceVerified A lt (PRA.under _ budget) (.impElim (PRA.under _ ih) (withinPrev lt))

/-- Quantifier-free induction on the number of saved denials. The last
admissible index is k+1, when the board includes the final marker. -/
def throughArchive (A : F)
    (budget : Proof Δ (funds A N s w))
    (base : Proof Δ (verified A a N p (mid N s x (lengthTwo k)) (post N s x k) d w .zero))
    (lt : Proof Δ (Internal.lower (.unary .succ k) j)) :
    Proof Δ (verified A a N p (mid N s x (lengthTwo k)) (post N s x k) d w j) := by
  let b := mid N s x (lengthTwo k)
  let out := post N s x k
  let P := archivePrefix A (rise a) (rise N) (rise p) (rise b) (rise out) (rise d) (rise w)
    (rise k) (.var 0)
  have allRows : Proof (funds A N s w :: Δ) (.all P) := by
    refine .induction P (freeArchivePrefix _ _ _ _ _ _ _ _ _ _) ?_ ?_
    · simp only [P,archivePrefix,Internal.lower,Formula.instantiate,Formula.subst,substVerified,
        Term.subst_binary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (PRA.under _ (PRA.under _ base))
    · simp only [P,archivePrefix,Internal.lower,atSuccessor,Formula.subst,substVerified,
        Term.subst_binary,Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      have e : rise (lengthTwo k) = lengthTwo (rise k) := by
        simp only [lengthTwo,rise,Term.rename_unary]
      unfold b out
      rw [Cert.riseMid,e,risePost]
      refine .impIntro (advanceArchive A (s := rise s) (x := rise x) (j := .var 0) ?_
        (.logical (.premise .zero)))
      rw [← riseFunds]
      exact .logical (.premise (.succ .zero))
  have h := Proof.allElim j (Proof.impElim (.impIntro allRows) budget)
  simp only [P,archivePrefix,Internal.lower,Formula.instantiate,Formula.subst,substVerified,
    Term.subst_binary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] at h
  exact .impElim h lt


def resultAt (A : F) (a N p b s d w j : Term n) :=
  let z := run A j a N b d w
  Formula.conj (Context.checks N p s (book z) (frame w j)
    (contextAt A j) (stackAt d (count b) w j) (proofs z))
    (saved A N p s j z)

/-- The same primitive recursion validates both the active list and the
two archives. A saved proof list is checked against its own page. -/
def finish (A : F) (x k : Term n)
    (budget : Proof Δ (funds A N s w))
    (store : Proof Δ (Store.valid N p s log stack trees))
    (old : Proof Δ (Context.usable N p s log w (neg (goal A)) d c)) :
    Proof Δ (resultAt A (seed A w d c log stack trees) N p (mid N s x (lengthTwo k))
      (post N s x k) d w (.unary .succ k)) := by
  have h := throughArchive A budget (beginVerified A x k store old) (withinSelf _)
  exact .conjIntro (moveBoard (finalBoard _ _ _) (.conjLeft h)) (.conjRight h)

def lastDenial (A : F) (x k labels : Term n)
    (budget : Proof Δ (funds A N s w))
    (store : Proof Δ (Store.valid N p s log stack trees))
    (old : Proof Δ (Context.usable N p s log w (neg (goal A)) d c)) :
    let b := mid N s x (lengthTwo k)
    let z := run A (.unary .succ k) (seed A w d c log stack trees) N b d w
    let denial := recordAt d (count b) w k
    Proof Δ (checked labels N p (post N s x k) (book z) (frame w k)
      (neg (question A)) denial (recovered A w k denial (proofs z))) :=
  fromStack A labels (.conjLeft (finish A x k budget store old)) (withinSelf _)

end Minimum.Build

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
