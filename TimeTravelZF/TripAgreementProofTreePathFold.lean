import TimeTravelZF.TripAgreementProofTreePathDecode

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

/-- Read the children before assembling a node. At a leaf both
lookups can be ignored. At a binder only the left lookup is used. -/
def foldStep (branch : Program 2) (assemble : Program 3) : Program 3 :=
  let get := fun bit => readTable.apply₃ (.proj 0) (.proj 1) (childCode bit)
  assemble.apply₃ ((paramCourse (decodeStep branch)).apply₂ (leftCode.apply₁ (.proj 0)) (.proj 2))
    (get (.zero 3)) (get (constNat 3 1))

variable (branch : Program 2) (assemble : Program 3)
def runAt (k r : Term n) := Term.binary (paramCourse (foldStep branch assemble)) k r
def lookup (i k r : Term n) :=
  Term.ternary .readTable k (.binary (paramTable (foldStep branch assemble)) k r) (childAddr i k)

def runEq (p d H r : Term n) :
    let k := addr H d p
    Proof Δ (.eq (runAt branch assemble k r)
      (.ternary assemble (request branch p r) (lookup branch assemble .zero k r)
        (lookup branch assemble .one k r))) := by
  let k := addr H d p
  let tab := Term.binary (paramTable (foldStep branch assemble)) k r
  let ys := input k tab r
  have cur : Proof Δ (.eq (.app (.proj 0) ys) k) := .equation (.proj 0 ys)
  have tbl : Proof Δ (.eq (.app (.proj 1) ys) tab) := .equation (.proj 1 ys)
  have bit : Proof Δ (.eq (.app (constNat 3 1) ys) .one) :=
    unaryComp .succ (.zero 3) ys (.equation (.zero ys))
  refine (courseEquation (foldStep branch assemble) k r).eqTrans ?_
  unfold foldStep
  exact ternaryComp assemble _ _ _ ys
    (binaryComp _ _ (.proj 2) ys ((unaryComp .leftCode _ ys cur).eqTrans (pairFields.left _ _))
      (.equation (.proj 2 ys)))
    (ternaryComp .readTable _ _ _ ys cur tbl (childEq (.zero 3) k tab r (.equation (.zero ys))))
    (ternaryComp .readTable _ _ _ ys cur tbl (childEq (constNat 3 1) k tab r bit))

variable {H : Term n}
def readChild (r : Term n) (ok : Proof Δ (allowed H d p c))
    (lt : Proof Δ (Internal.lower c (.unary .succ b))) (bit : Proof Δ (Internal.lower .one i)) :
    Proof Δ (.eq (lookup branch assemble i (addr H d p) r)
      (runAt branch assemble (addr H (.unary .pred d) (push i p)) r)) := by
  have e := addressEq i (nonempty ok lt) H p
  exact (mapThree .readTable (.refl _) (.refl _) e).eqTrans
    (paramRead (foldStep branch assemble) r (smaller ok lt bit))

def both (r : Term n) (ok : Proof Δ (allowed H d p (node f a b))) :
    Proof Δ (.eq (runAt branch assemble (addr H d p) r)
      (.ternary assemble (request branch p r)
        (runAt branch assemble (addr H (.unary .pred d) (push .zero p)) r)
        (runAt branch assemble (addr H (.unary .pred d) (push .one p)) r))) :=
  (runEq branch assemble p d H r).eqTrans (mapThree assemble (.refl _)
    (readChild branch assemble r ok (leftSmaller f a b) (fitOfGap (zeroAdd _)))
    (readChild branch assemble r ok (rightSmaller f a b) (withinSelf _)))

def run (c r : Term n) := runAt branch assemble (addr c c .zero) r

def startEq (f a b r : Term n) :
    let H := node f a b
    Proof Δ (.eq (run branch assemble H r)
      (.ternary assemble r
        (runAt branch assemble (addr H (.unary .pred H) (push .zero .zero)) r)
        (runAt branch assemble (addr H (.unary .pred H) (push .one .zero)) r))) :=
  (both branch assemble r (root (node f a b))).eqTrans
    (mapThree assemble (atRoot branch r) (.refl _) (.refl _))
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
