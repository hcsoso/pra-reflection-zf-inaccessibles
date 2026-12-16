import TimeTravelZF.TripAgreementProofTreeDepthSmaller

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

def trace (m k : Term n) := push (plus m k) (.binary trailCode k m)
def argument (m k x : Term n) :=
  let row := trace m k
  tagTerm 3 (pair (plus m k) (evidencePair (tagTerm 1 (push (owner x) row)) (tagTerm 1 row)))
def tokenAt (ctx xs a : Term n) := Exit.get ctx xs (tagTerm 4 a)

variable {ys : Fin 3 → Term n} {frame deps m : Term n}
def plan (h : Multi.Info Δ ys x m (pair a b) ctx w xs)
    (sel : Proof Δ (Exit.selected ctx xs (neg (Row.supply a b)) (Travel.denial y r frame deps))) :
    let entry := tokenAt ctx xs a
    let k := Term.binary numberAt w b
    Proof Δ (.eq (.app Plans.supplyPlan ys)
      (Multi.request (Birth.tape (base entry) (.unary .succ k)) y r frame deps
        (argument m k entry))) := by
  have z := numeralEquation (Δ := Δ) ys 0
  have o := numeralEquation (Δ := Δ) ys 1
  have key := firstField h.body
  have q := secondField h.body
  have entry := ternaryComp readSlot _ _ _ ys h.context h.slots (fixedEq 4 key)
  have chain := moreEq entry
  have root := firstEq chain
  have last := firstEq (moreEq (moreEq chain))
  have k := binaryComp numberAt _ _ ys h.frame q
  have lastDot := binaryComp .add _ _ ys h.width k
  have tail := binaryComp trailCode _ _ ys k h.width
  have row := binaryComp .nodeCode _ _ ys lastDot tail
  have proof := fixedEq 2 (binaryComp .pairCode _ _ ys
    (fixedEq 1 (binaryComp .nodeCode _ _ ys last row)) (fixedEq 1 row))
  have f := fixedEq 1 (binaryComp .pairCode _ _ ys z (binaryComp .add _ _ ys key o))
  have g := fixedEq 5 (binaryComp .pairCode _ _ ys q z)
  have dst := fixedEq 10 (fixedEq 9 (binaryComp .pairCode _ _ ys f g))
  have len := (binaryComp .add _ _ ys k o).eqTrans ((addSucc _ .zero).eqTrans (mapOne .succ (addZero _)))
  have draw := fixedEq 0 (binaryComp .pairCode _ _ ys root len)
  exact h.answer dst sel (binaryComp .nodeCode _ _ ys draw z)
    (fixedEq 3 (binaryComp .pairCode _ _ ys lastDot proof))

def emitSupply (N p g s pc w : Term n)
    (sel : Proof Δ (Exit.selected ctx xs (neg (Row.supply a b)) (Travel.denial y r frame deps))) :
    let entry := tokenAt ctx xs a
    let k := Term.binary numberAt w b
    Proof Δ (.eq (.ternary Reindex.emit N p (Anchor.packed g s (Multi.leaf 23 (pair a b) ctx pc w xs)))
      (.ternary afterCode N (pair (tableAt p) (.unary .succ s))
        (Multi.request (Birth.tape (base entry) (.unary .succ k)) y r frame deps
          (argument (count s) k entry)))) := by
  have h := Multi.route (Δ := Δ) N (tableAt p) g s .zero 23 (pair a b) ctx .zero .zero pc w xs
  exact Multi.planned N p g s .zero 23 (pair a b) ctx .zero .zero pc w xs (prep := Plans.supplyPlan)
    (h.supply (h.miss 17 (by decide) (h.miss 21 (by decide) (h.hit (.refl _)))))
    (plan (Multi.info _ _ _ _ _ _ _) sel)

def step (old : Synced Δ driver p i g s (Multi.leaf 23 (pair a b) ctx pc w xs))
    (room : Proof Δ (Reindex.room s))
    (ok : Proof Δ (safe s (tokenAt ctx xs a)))
    (sel : Proof Δ (Exit.selected ctx xs (neg (Row.supply a b)) (Travel.denial y r frame deps)))
    (ret : Proof Δ (Denials.live ((source driver).budget p) s y r j c d u v (Row.supply a b))) :
    let N := (source driver).budget p
    let entry := tokenAt ctx xs a
    let k := Term.binary numberAt w b
    let length := Term.unary .succ k
    Synced Δ driver p (.unary .succ i)
      (push (Travel.move y r y r j) (push (action (base entry) length) g))
      (result (output N s (base entry) length) c d u v j r)
      (Exit.next (tableAt p) frame deps (argument (count s) k entry) j) := by
  have valid := Proof.conjLeft (Proof.conjRight old.state)
  have play := (Multi.empty valid).draw (ready ok room) (Proof.succNotZero (.binary numberAt w b))
  have ret' := Birth.positiveReturn (base (tokenAt ctx xs a))
    (Denials.unpack (.conjLeft ret)) (Denials.positive _) (Proof.succNotZero (.binary numberAt w b))
  exact Multi.finish old play ret' (emitSupply _ _ _ _ _ _ sel)
end Bank
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
