import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealTicket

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

namespace Seal
variable {tape bound e yes : Term n}

def check (s tape bound x y e : Term n) :=
  let l := lhs e
  let r := fst (rhs e)
  let data := snd (rhs e)
  let a := point s l
  let d := point s r
  Formula.conj (.eq e (Env.frozen 5 l r data))
    (.conj (loc s l r a d)
      (.conj (images s d (fst data) (fst (snd data)) x y)
        (ticket tape bound (Travel.stamp d) data)))

def moveImage (dot : Proof Δ (.eq d a)) (idx : Proof Δ (.eq i k))
    (h : Proof Δ (atImage s d i x)) : Proof Δ (atImage s a k x) :=
  witness ((mapTwo Lists.lookup
    (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode dot.symmEq))) idx.symmEq).eqTrans
      (.conjLeft h)) (.conjRight h)

def moveLoc (left : Proof Δ (.eq l i)) (right : Proof Δ (.eq r j))
    (h : Proof Δ (loc s l r a d)) :
    Proof Δ (loc s i j (point s i) (point s j)) := by
  have old := readLoc h
  have key := (mapTwo Lists.lookup (.refl _) left.symmEq).eqTrans old.key
  have mark := (mapTwo Lists.lookup (.refl _) right.symmEq).eqTrans old.mark
  have A := Inputs.value key
  have D := Inputs.value mark
  have ha := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode A))
  have hd := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode D))
  exact .conjIntro (key.eqTrans (mapOne .succ A.symmEq))
    (.conjIntro (mark.eqTrans (mapOne .succ D.symmEq))
      (.conjIntro ((mapOne .leftCode A).eqTrans old.shape.keyRoof)
        (.conjIntro ((mapOne .leftCode D).eqTrans old.shape.markRoof)
          (hd.eqTrans (old.shape.last.eqTrans
            (mapTwo Batch.extend (mapTwo .nodeCode left (.refl _)) ha.symmEq))))))

def pack (eq : Proof Δ (.eq e (Env.frozen 5 l r f))) (whereAt : Proof Δ (loc s l r a d))
    (ims : Proof Δ (images s d (fst f) (fst (snd f)) x y))
    (row : Proof Δ (ticket tape bound (Travel.stamp d) f)) :
    Proof Δ (check s tape bound x y e) := by
  have pr := (tailEqOf eq).eqTrans (tailEq _ _)
  have L := (Annotation.head pr).symmEq
  have R := (Annotation.head (Annotation.tail pr)).symmEq
  have F := (Annotation.tail (Annotation.tail pr)).symmEq
  have D := (Inputs.value ((mapTwo Lists.lookup (.refl _) R.symmEq).eqTrans (readLoc whereAt).mark)).symmEq
  exact .conjIntro (eq.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .pairCode L (mapTwo .pairCode R F))))
    (.conjIntro (moveLoc L R whereAt)
      (.conjIntro (.conjIntro (moveImage D (mapOne .leftCode F) (.conjLeft ims))
        (moveImage D (mapOne .leftCode (mapOne .rightCode F)) (.conjRight ims)))
        (reticket (mapOne .leftCode (mapOne .rightCode D)) F row)))

end Seal
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
