import TimeTravelZF.TripAgreementProofTreePathInduction
import TimeTravelZF.TripAgreementProofTreePathFold
import TimeTravelZF.CertificatePathLogicalSteps

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.PathFold
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel (pair fst snd)
open TreeScan.Travel.Inputs (Test.correct)
open TreeScan.Travel.Agreement.ProofTree
variable {n : Nat} {Δ : List (Formula n)} {H r d p a b x y z i : Term n}


structure Engine where
  measure : Program 1
  branch : Program 2
  assemble : Program 3
  accept : Program 2

namespace Engine
variable (E : Engine)

def frame (p r : Term n) := Path.request E.branch p r
def result (H r d p : Term n) :=
  Path.runAt E.branch E.assemble (Path.addr H d p) r
def valid (x y : Term n) := Formula.eq (.binary E.accept x y) .one
def size (x : Term n) := Term.unary E.measure x
def law (H r d p : Term n) :=
  Formula.imp (Path.allowed H d p (E.size (E.frame p r)))
    (E.valid (E.frame p r) (E.result H r d p))

def schema := E.law (n := 4) (.var 0) (.var 1) (.var 2) (.var 3)
theorem plain : QuantifierFree E.schema :=
  .imp (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))) (.eq _ _)

theorem specialize (ρ : Fin 4 → Term n) :
    E.schema.subst ρ = E.law (ρ 0) (ρ 1) (ρ 2) (ρ 3) := by
  simp only [schema,law,Path.allowed,lower,Path.limit,Path.depth,valid,result,Path.runAt,Path.addr,
    Path.radius,TreeScan.Travel.plus,pair,size,frame,Path.request,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_one,Term.subst]

def slots4 (H r d p : Term n) : Fin 4 → Term n :=
  Fin.cases H (Fin.cases r (Fin.cases d (Fin.cases p Fin.elim0)))
def packed (a b : Term n) := slots4 (fst b) (snd b) (snd a) (fst a)
def template := E.law (n := 2) (fst (.var 1)) (snd (.var 1)) (snd (.var 0)) (fst (.var 0))
def test := TreeScan.Travel.Inputs.Test.code E.template

theorem packedSub (a b : Term n) :
    E.template.subst (Scan.slots a b) = E.schema.subst (packed a b) := by
  rw [specialize]
  simp only [template,law,Path.allowed,lower,Path.limit,Path.depth,valid,result,Path.runAt,Path.addr,
    Path.radius,TreeScan.Travel.plus,pair,size,frame,Path.request,fst,snd,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_one,Term.subst,Scan.slots,Fin.cases_zero]
  rfl

theorem free : QuantifierFree E.template :=
  .imp (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))) (.eq _ _)

def fields (H r d p : Term n) (j : Fin 4) :
    Proof Δ (.eq (packed (pair p d) (pair H r) j) (slots4 H r d p j)) := by
  refine Fin.cases (pairFields.left H r) (fun k => ?_) j
  refine Fin.cases (pairFields.right H r) (fun k => ?_) k
  refine Fin.cases (pairFields.right p d) (fun k => ?_) k
  exact Fin.cases (pairFields.left p d) (fun k => Fin.elim0 k) k

def give (h : Proof Δ (E.law H r d p)) : Proof Δ (Path.query E.test H r d p) := by
  refine (TreeScan.Travel.Inputs.Test.correct (Scan.slots (pair p d) (pair H r)) E.free).give ?_
  rw [packedSub]
  refine AnswerCode.Route.Compiler.transport E.plain (fun j => (fields H r d p j).symmEq) ?_
  rw [specialize]
  exact h

def take (h : Proof Δ (Path.query E.test H r d p)) : Proof Δ (E.law H r d p) := by
  have q := (TreeScan.Travel.Inputs.Test.correct (Scan.slots (pair p d) (pair H r)) E.free).take h
  rw [packedSub] at q
  have u := AnswerCode.Route.Compiler.transport E.plain (fields H r d p) q
  rw [specialize] at u
  exact u

end Engine

end TimeTravelZF.Arithmetic.Certificate.PathFold