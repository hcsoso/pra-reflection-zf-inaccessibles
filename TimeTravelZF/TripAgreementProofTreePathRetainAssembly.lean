import TimeTravelZF.TripAgreementProofTreePathRetainRequests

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

/-- Reindexing updates the formula and the environment. It leaves
physical evidence and the pointer to the archived caller untouched. -/
def result (q a b : Term n) :=
  node (header (label q) (payload q) (target q) (pointer (cert q)))
    (useLeft (label q) a) (useRight (label q) b)

def assemble : Program 3 := Test.term (result (.var 0) (.var 1) (.var 2))

theorem resultSubst (q a b : Term n) :
    (result (.var 0) (.var 1) (.var 2)).subst (input q a b) = result q a b := by
  simp only [result,target,label,payload,cert,useLeft,useRight,firstChild,
    secondChild,pick,gap,Commute.delta,node,header,pointer,details,hd,fst,snd,pair,
    Term.numeral,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
  rfl

def assembleEq (q a b : Term n) : Proof Δ (.eq (.ternary assemble q a b) (result q a b)) := by
  have e := Test.termEq (Δ := Δ) (input q a b) (result (.var 0) (.var 1) (.var 2))
  rw [resultSubst] at e
  exact e

def ptrEq (e : Proof Δ (.eq q c)) : Proof Δ (.eq (pointer q) (pointer c)) :=
  mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .leftCode (mapOne .pred e))))

def deliver (e : Proof Δ (.eq q (pack t v f x c h m y g)))
    (kids : Proof Δ (children f a b u w)) :
    Proof Δ (.eq (.ternary assemble q a b) (node (header f x v (pointer c)) u w)) := by
  have L := Annotation.head e
  have R := Annotation.tail e
  have F := Annotation.head (Annotation.head R)
  have gapEq (j : Nat) : Proof Δ (.eq (gap (label q) j) (gap f j)) := by
    have tag := mapOne .leftCode (mapOne .pred F)
    exact mapTwo .add (mapTwo .sub tag (.refl _)) (mapTwo .sub (.refl _) tag)
  have A := mapThree .ifZero (gapEq 9) (.refl a)
    (mapThree .ifZero (gapEq 10) (.refl a) (mapThree .ifZero (gapEq 11) (.refl a) (.refl .zero)))
  have B := mapThree .ifZero (gapEq 9) (.refl b) (.refl .zero)
  have X := Annotation.tail (Annotation.head R)
  have C := Annotation.head (Annotation.tail R)
  exact (assembleEq q a b).eqTrans (mapTwo .nodeCode
    (mapTwo .pairCode F (mapTwo .pairCode X (mapTwo .pairCode (Annotation.tail L) (ptrEq C))))
    (mapTwo .pairCode (A.eqTrans (.conjLeft kids)) (B.eqTrans (.conjRight kids))))

def rebuild (k v f x c h y g : Term n) :=
  run branch assemble c (pack k v f x c h .zero y g)

def samePacket (k v f x c h y g : Term n) :
    Proof Δ (.eq (pointer (rebuild k v f x c h y g)) (pointer c)) := by
  let r := pack k v f x c h .zero y g
  let a := lookup branch assemble .zero (addr c c .zero) r
  let b := lookup branch assemble .one (addr c c .zero) r
  have eq := (runEq (Δ := Δ) branch assemble .zero c c r).eqTrans
    ((mapThree assemble (atRoot branch r) (.refl a) (.refl b)).eqTrans (assembleEq _ _ _))
  have e : Proof Δ (.eq r (pack k v f x c h .zero y g)) := .refl _
  exact (ptrEq eq).eqTrans ((packetEq _ _ _ _ _ _).eqTrans
    (ptrEq (Annotation.head (Annotation.tail (Annotation.tail e)))))

end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
