import TimeTravelZF.TripAgreementProofTreePathRequests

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
/-- Both environments receive the actual witness. The fields t and h
are the original renaming key and its remaining allowance. Only an
object binder uses a unit of this allowance. -/
def objectChild (t v f x c h m y g : Term n) :=
  pack t (Env.extended false v (lhs x)) (tl f) (rhs x) (lhs c)
    (.unary .pred h) m (Env.extended false y (lhs x)) (tl g)

def descend (i t v f x c h m y g : Term n) :=
  pick (gap f 9) (pick i (leftReq t v f x c h m y g) (rightReq t v f x c h m y g))
    (pick (gap f 10) (objectChild t v f x c h m y g) (numberReq t v f x c h m y g))

def body : Term 10 := descend (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
  (.var 6) (.var 7) (.var 8) (.var 9)
def branch : Program 2 := .comp (Test.term body) (Test.pack projections)

set_option maxHeartbeats 1000000 in
theorem substBody (i t v f x c h m y g : Term n) :
    body.subst (tuple i t v f x c h m y g) = descend i t v f x c h m y g := by
  simp only [body,descend,pick,gap,Commute.delta,leftReq,rightReq,objectChild,numberReq,
    pack,Env.extended,lhs,rhs,hd,tl,pair,Term.numeral,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
  rfl

def branchEq (i : Term n) (e : Proof Δ (.eq q (pack t v f x c h m y g))) :
    Proof Δ (.eq (.binary branch i q) (descend i t v f x c h m y g)) := by
  have L := Annotation.head e
  have R := Annotation.tail e
  have B := Annotation.head R
  have C := Annotation.tail R
  have D := Annotation.head (Annotation.tail C)
  have E := Annotation.tail (Annotation.tail C)
  have slots : ∀ j, Proof Δ (.eq (fieldsOf i q j) (tuple i t v f x c h m y g j)) :=
    consEq (.refl i) (consEq (Annotation.head L) (consEq (Annotation.tail L)
      (consEq (Annotation.head B) (consEq (Annotation.tail B) (consEq (Annotation.head C)
      (consEq (Annotation.head D) (consEq (Annotation.tail D) (consEq (Annotation.head E)
      (consEq (Annotation.tail E) (fun z => Fin.elim0 z))))))))))
  have res := Test.termEq (Δ := Δ) (tuple i t v f x c h m y g) body
  rw [substBody] at res
  refine Proof.eqTrans ?_ res
  refine Proof.replaceArgs (f := Test.term body) (xs := argumentTerms (binaryArgs i q)
    (Test.pack projections)) (.equation (.comp _ _ _)) ?_
  intro j
  rw [Test.unpack]
  have p := Test.termEq (Δ := Δ) (binaryArgs i q) (fieldsOf (.var 0) (.var 1) j)
  rw [project] at p
  exact p.eqTrans (slots j)

end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
