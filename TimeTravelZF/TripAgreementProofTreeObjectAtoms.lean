import TimeTravelZF.TripAgreementProofTreeObjectFrame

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
namespace ObjectLift
open Library.Encode Source.Quote
open ObjectWalk Occurrence
variable {σ τ : Nat → Nat}
open Lowering
open Track.Batch.Numerical (replace)
open Cert.Vault.Dynamic (reveal)
open Cert.Vault.Dynamic.Project (splitPair)

/-- A source code of zero also has tag zero. No decomposition of the
source as a nonzero pair is needed for the three binary atoms. -/
def twoSlots (j : Nat) (lt : j < 3) (a b : Nat) :
    Preserves Δ σ τ (val (fixed j (mk (lit (σ a)) (lit (σ b)))))
      (val (fixed j (mk (lit (τ a)) (lit (τ b))))) := by
  refine quoted (Library.Encode.tag j (Library.Encode.join (ident _) (ident _)))
    (Library.Encode.tag j (Library.Encode.join (ident _) (ident _))) ?_
  intro f r t q u v F L R S old
  have info := expose old
  have e := (Proof.conjLeft info).eqTrans (headEq _ _)
  have h := Proof.impElim (Proof.conjLeft (Proof.conjLeft (Proof.conjRight (Proof.conjRight info))))
    (replaceBound (.refl _) e.symmEq (Raise.numeralLe j 2 (by omega)))
  have left := F.move a (recast (.refl _) (ObjectWalk.leftField j _ _).symmEq (.conjLeft h))
  have right := F.move b (recast (.refl _) (ObjectWalk.rightField j _ _).symmEq (.conjRight h))
  exact ObjectWalk.leaf e (headEq _ _) (by omega)
    (.conjIntro (.impIntro (.conjIntro
      (PRA.under _ (recast (.refl _) (ObjectWalk.leftField j _ _) left))
      (PRA.under _ (recast (.refl _) (ObjectWalk.rightField j _ _) right))))
      (.conjIntro (tooLow e lt) (skip e (by omega))))

def oneSlot (j : Nat) (lo : 3 ≤ j) (hi : j ≤ 4) (a : Nat) :
    Preserves Δ σ τ (val (fixed j (lit (σ a)))) (val (fixed j (lit (τ a)))) := by
  refine quoted (Library.Encode.tag j (ident _)) (Library.Encode.tag j (ident _)) ?_
  intro f r t q u v F L R S old
  have e := (Proof.conjLeft (expose old)).eqTrans (headEq _ _)
  have e' : Proof Δ (.eq (hd f) (.numeral (j-1+1))) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
    exact e
  have eq := reveal (j := j-1) e'
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at eq
  exact replace eq.symmEq (.refl _) (makeSingle j lo hi _ (F.move a
    (readSingle j lo hi (replace eq (.refl _) old))))

def rowSlot (P : Program 2) (a : Nat) :
    Preserves Δ σ τ (val (fixed 5 (mk P (lit (σ a))))) (val (fixed 5 (mk P (lit (τ a))))) := by
  refine quoted (Library.Encode.tag 5 (Library.Encode.join (ident _) (ident _)))
    (Library.Encode.tag 5 (Library.Encode.join (ident _) (ident _))) ?_
  intro f r t q u v F L R S old
  have eq := splitPair (j := 4) ((Proof.conjLeft (expose old)).eqTrans (headEq _ _))
  exact replace eq.symmEq (.refl _) (makeRow _ _ _ (F.move a (ObjectWalk.readRow (replace eq (.refl _) old))))

def noSlots (j : Nat) (lo : 5 < j) (hi : j < 8) (P : Program 2) :
    Preserves Δ σ τ (val (fixed j P)) (val (fixed j P)) := by
  refine quoted (Library.Encode.tag j (ident P)) (Library.Encode.tag j (ident P)) ?_
  intro f r t q u v F L R S old
  have e := (Proof.conjLeft (expose old)).eqTrans (headEq _ _)
  exact ObjectWalk.leaf e (headEq _ _) hi (noAtoms _ _ _ e lo)
end ObjectLift
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
