import TimeTravelZF.TripAgreementProofTreePathOutput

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

open Cert (sent)
open Annotation (origin)

def leftReq (t v f x c h m y g : Term n) :=
  pack t v (lhs f) (lhs x) (lhs c) h m y (lhs g)
def rightReq (t v f x c h m y g : Term n) :=
  pack t v (rhs f) (rhs x) (rhs c) h m y (rhs g)
def objectReq (t v f x c h m y g : Term n) :=
  pack t (Env.extended false v (lhs (sent (origin t) x))) (tl f) (rhs x) (lhs c)
    (push .zero h) (push (lhs x) m) (Env.extended false y (lhs x)) (tl g)
def numberReq (t v f x c h m y g : Term n) :=
  pack t (Env.extended true v (lhs x)) (tl f) (rhs x) (lhs c)
    h m (Env.extended true y (lhs x)) (tl g)

/-- Only pair nodes inspect the direction. On terminal nodes the
assembler ignores both recursive outputs, so the default is harmless. -/
def descend (i t v f x c h m y g : Term n) :=
  pick (gap f 9) (pick i (leftReq t v f x c h m y g) (rightReq t v f x c h m y g))
    (pick (gap f 10) (objectReq t v f x c h m y g) (numberReq t v f x c h m y g))

def body : Term 10 := descend (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
  (.var 6) (.var 7) (.var 8) (.var 9)
def tuple (i t v f x c h m y g : Term n) : Fin 10 → Term n :=
  Fin.cases i (Fin.cases t (Fin.cases v (Fin.cases f (Fin.cases x (Fin.cases c
    (Fin.cases h (Fin.cases m (Fin.cases y (Fin.cases g Fin.elim0)))))))))

def fieldsOf (i q : Term n) :=
  tuple i (note q) (target q) (label q) (payload q) (cert q)
    (fst (fst (extra q))) (snd (fst (extra q))) (fst (snd (extra q))) (snd (snd (extra q)))

def projections : Fin 10 → Program 2 := fun j => Test.term (fieldsOf (.var 0) (.var 1) j)
def branch : Program 2 := .comp (Test.term body) (Test.pack projections)

set_option maxHeartbeats 1000000 in
theorem substBody (i t v f x c h m y g : Term n) :
    body.subst (tuple i t v f x c h m y g) = descend i t v f x c h m y g := by
  simp only [body,descend,pick,gap,Commute.delta,leftReq,rightReq,objectReq,numberReq,
    pack,Env.extended,sent,origin,lhs,rhs,hd,tl,push,pair,fst,snd,Term.numeral,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
  rfl

def binaryArgs (i q : Term n) : Fin 2 → Term n := Fin.cases i (Fin.cases q Fin.elim0)

theorem project (i q : Term n) (j : Fin 10) :
    (fieldsOf (.var 0) (.var 1) j).subst (binaryArgs i q) = fieldsOf i q j := by
  refine Fin.cases ?_ (fun j1 => ?_) j
  rotate_left 1
  refine Fin.cases ?_ (fun j2 => ?_) j1
  rotate_left 1
  refine Fin.cases ?_ (fun j3 => ?_) j2
  rotate_left 1
  refine Fin.cases ?_ (fun j4 => ?_) j3
  rotate_left 1
  refine Fin.cases ?_ (fun j5 => ?_) j4
  rotate_left 1
  refine Fin.cases ?_ (fun j6 => ?_) j5
  rotate_left 1
  refine Fin.cases ?_ (fun j7 => ?_) j6
  rotate_left 1
  refine Fin.cases ?_ (fun j8 => ?_) j7
  rotate_left 1
  refine Fin.cases ?_ (fun j9 => ?_) j8
  rotate_left 1
  refine Fin.cases ?_ (fun j10 => ?_) j9
  rotate_left 1
  exact Fin.elim0 j10
  all_goals simp only [fieldsOf,tuple,note,target,label,payload,cert,extra,fst,snd,Term.subst_unary,Term.subst,Fin.cases_zero,Fin.cases_succ] <;> rfl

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
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
