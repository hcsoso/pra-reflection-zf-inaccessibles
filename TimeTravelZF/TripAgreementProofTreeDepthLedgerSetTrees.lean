import TimeTravelZF.TripAgreementProofTreeDepthLedgerBetween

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

namespace TriggerDraw
open Support.Check.Origin (leftHole rightHole colHole)


def verified (labels N p s log w f x c : Term n) :=
  Formula.conj (Minimum.checked labels N p s log w f x c) (Physical.ok s c)

def join (l : Proof Δ (verified labels N p s log w f x a))
    (r : Proof Δ (verified labels N p s log w g y b)) :
    Proof Δ (verified labels N p s log w (joinCode 9 f g) (evidencePair x y)
      (pairProof w f g x y a b)) := by
  have L := Proof.conjLeft l
  have R := Proof.conjLeft r
  have A := Proof.conjRight (Proof.conjRight L)
  have B := Proof.conjRight (Proof.conjRight R)
  exact .conjIntro (.conjIntro (ProofTree.combine .zero (.conjLeft L) (.conjLeft R))
    (.conjIntro (Inspect.combine (.conjLeft (.conjRight L)) (.conjLeft (.conjRight R)))
      (.conjIntro (Deep.combine (.conjLeft A) (.conjLeft B))
        (TreeCheck.combine (.conjRight A) (.conjRight B)))))
    (Physical.combine (.conjRight l) (.conjRight r))

def witness (self : Proof Δ (agrees s i i))
    (h : Proof Δ (verified labels N p s log (Env.extended false w i) f x a)) :
    let F := tagTerm 10 f
    let X := tagTerm 3 (pair i x)
    Proof Δ (verified labels N p s log w F X (node (header F X w .zero) a .zero)) := by
  have L := Proof.conjLeft h
  have A := Proof.conjRight (Proof.conjRight L)
  exact .conjIntro (.conjIntro (packObject .zero .zero self (.conjLeft L))
    (.conjIntro (Inspect.object (.conjLeft (.conjRight L)))
      (.conjIntro (Deep.object (.conjLeft A)) (TreeCheck.object (.conjRight A)))))
    (Physical.object (.conjRight h))

def precedence (h : Proof Δ (boundedEdge s (Facts.pt w i) (Facts.pt w j))) :
    Proof Δ (verified labels N p s log w (joinCode 2 i j) atom
      (Depth.atom w (joinCode 2 i j) atom)) :=
  .conjIntro (.conjIntro (plain (q := 2) (by decide))
    (.conjIntro (Inspect.leaf (by decide) (Atomic.other (by decide) (by decide) (by decide) (by decide)))
      (.conjIntro (Deep.graphLeaf (by decide))
        (TreeCheck.leaf (by decide) (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide))))))
    (Physical.leaf (by decide) (Physical.order h))

def denial (h : Proof Δ (Minimum.checked labels N p s log w (neg f) x
    (node (header (neg f) x w z) .zero .zero))) :
    Proof Δ (verified labels N p s log w (neg f) x (node (header (neg f) x w z) .zero .zero)) :=
  .conjIntro h (Physical.leaf (q := 8) (by decide) (Physical.other (by decide) (by decide) (by decide)))

def body (i b c : Term n) :=
  joinCode 9 (joinCode 2 (plus i .one) .zero)
    (joinCode 9 (joinCode 2 .zero (plus b .one)) (joinCode 9 (neg (leftHole c)) (neg (rightHole c))))

def insertTree (s w i b c l r : Term n) :=
  let v := Env.extended false w (plus (count s) .one)
  let L := neg (leftHole c)
  let R := neg (rightHole c)
  let x := recordAt w (count s) (Support.clock s) c 3 1 4
  let y := recordAt w (count s) (Support.clock s) c 4 1 8
  let first := joinCode 2 (plus i .one) .zero
  let second := joinCode 2 .zero (plus b .one)
  let both := pairProof v L R x y (node (header L x v l) .zero .zero) (node (header R y v r) .zero .zero)
  let tail := pairProof v second (joinCode 9 L R) atom (evidencePair x y) (Depth.atom v second atom) both
  let all := pairProof v first (joinCode 9 second (joinCode 9 L R)) atom
    (evidencePair atom (evidencePair x y)) (Depth.atom v first atom) tail
  node (header (tagTerm 10 (body i b c)) (insertArg (count s) (insertData s w c)) w .zero) all .zero

def collectTree (s w a c z : Term n) :=
  let v := Env.extended false w (plus (count s) (.numeral 5))
  let f := neg (colHole a c)
  let x := collectData s w a c
  node (header (tagTerm 10 f) (collectArg (count s) x) w .zero)
    (node (header f x v z) .zero .zero) .zero

end TriggerDraw
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
