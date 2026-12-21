import TimeTravelZF.CertificateBundlePairStep
import TimeTravelZF.CertificateFoldEngine

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.PathFold
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel (pair fst snd)
open TreeScan.Travel.Inputs (Test.correct)
open TreeScan.Travel.Agreement.ProofTree
variable {n : Nat} {Δ : List (Formula n)} {H r d p a b x y z i : Term n}



open PRA.Specialize (closed termComp formulaComp)
open TreeScan.Travel.Inputs
namespace Packed
variable {c t : Term n}

/-- Variable zero retains the root. The second variable carries the current
request and both recursive results. -/
def params (x a b : Term n) := Scan.slots (fst x) (pair x (pair a b))
def request : Term 2 := fst (.var 1)
def first : Term 2 := fst (snd (.var 1))
def last : Term 2 := snd (snd (.var 1))
def root : Term 2 := .var 0

def assembly (code : Term 2) : Program 3 :=
  Test.term (code.subst (params (.var 0) (.var 1) (.var 2)))

theorem subParams (σ : Fin 3 → Term n) :
    (fun j => (params (.var 0) (.var 1) (.var 2) j).subst σ) =
      params (σ 0) (σ 1) (σ 2) := by
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)) j <;>
    simp only [params,Scan.slots,Fin.cases_zero,Fin.cases_succ,fst,pair,Term.subst_unary,
      Term.subst_binary,Term.subst] <;> rfl

def assembled (code : Term 2) (x a b : Term n) :
    Proof Δ (.eq (.ternary (assembly code) x a b) (code.subst (params x a b))) := by
  have h := Test.termEq (Δ := Δ) (Scan.inputs x a b) (code.subst (params (.var 0) (.var 1) (.var 2)))
  rw [termComp,subParams] at h
  exact h

def current (x a b : Term n) :
    Proof Δ (.eq (request.subst (params x a b)) x) := by
  rw [request,fst,Term.subst_unary]
  exact pairFields.left x (pair a b)

def rootEq (x a b : Term n) :
    Proof Δ (.eq (root.subst (params x a b)) (fst (request.subst (params x a b)))) :=
  mapOne .leftCode (current x a b).symmEq

def firstEq (x a b : Term n) :
    Proof Δ (.eq (first.subst (params x a b)) a) := by
  simp only [first,fst,snd,Term.subst_unary]
  exact (mapOne .leftCode (pairFields.right x (pair a b))).eqTrans (pairFields.left a b)

def lastEq (x a b : Term n) :
    Proof Δ (.eq (last.subst (params x a b)) b) := by
  simp only [last,snd,Term.subst_unary]
  exact (mapOne .rightCode (pairFields.right x (pair a b))).eqTrans (pairFields.right a b)

end Packed
end TimeTravelZF.Arithmetic.Certificate.PathFold