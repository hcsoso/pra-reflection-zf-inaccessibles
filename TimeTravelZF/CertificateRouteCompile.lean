import TimeTravelZF.CertificateRouteService

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 2000000

namespace Route

open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs.Test (correct)
variable {s e u r : Term n}

namespace Compiler
open Concrete Enumeration
open Script.Scan (scopeValue nonzeroTerm)
open Bounds (inForm)
open PRA.Specialize (termComp formulaComp closed)
variable {m : Nat} {Γ : List (Formula 2)}


/-- Evaluate a quantifier-free law at equal argument lists. This handles
a complete checker equation in one step, including nested substitutions. -/
def transport {A : Formula m} (q : QuantifierFree A) {σ τ : Fin m → Term n}
    (eq : ∀ i, Proof Δ (.eq (σ i) (τ i))) (h : Proof Δ (A.subst σ)) :
    Proof Δ (A.subst τ) := by
  have v := (correct σ q).give h
  have e := Proof.replaceArgs (f := TreeScan.Travel.Inputs.Test.code A)
    (xs := σ) (ys := τ) (.refl _) eq
  exact (correct τ q).take (e.symmEq.eqTrans v)

def args (w x a i c : Term n) : Fin 5 → Term n :=
  Fin.cases w (Fin.cases x (Fin.cases a (Fin.cases i (Fin.cases c Fin.elim0))))

def inputs (p r c : Term n) := args (head p) (rest p) (head r) (rest r) c

def packInputs (w x a i c : Term n) (k : Fin 5) :
    Proof Δ (.eq (inputs (cons w x) (cons a i) c k) (args w x a i c k)) := by
  refine Fin.cases (pairFields.tailNode w x) (fun k => ?_) k
  refine Fin.cases (pairFields.headNode w x) (fun k => ?_) k
  refine Fin.cases (pairFields.tailNode a i) (fun k => ?_) k
  refine Fin.cases (pairFields.headNode a i) (fun k => ?_) k
  exact Fin.cases (.refl c) (fun i => Fin.elim0 i) k

theorem inputSub (σ : Fin 2 → Term n) (c : Term 2) :
    (fun i => (inputs (.var 0) (.var 1) c i).subst σ) =
      inputs (σ 0) (σ 1) (c.subst σ) := by
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k))))) i <;>
    simp only [inputs,args,head,rest,Fin.cases_zero,Fin.cases_succ,Term.subst_unary,Term.subst] <;> rfl

def programFor (c : Term 2) :=
  (Uniform.compile c).apply₂ (.proj 2 : Program 3) (nodeCode.apply₂ (.proj 0) (.proj 1))

def programEq (c : Term 2) (w x a i : Term n) :
    Proof Δ (.eq (.ternary (programFor c) a i (cons w x))
      (c.subst (slots (cons w x) (cons a i)))) := by
  let σ : Fin 3 → Term n := Fin.cases a (Fin.cases i (Fin.cases (cons w x) Fin.elim0))
  have l : Proof Δ (.eq (.app (.proj 0) σ) a) := .equation (.proj 0 σ)
  have r : Proof Δ (.eq (.app (.proj 1) σ) i) := .equation (.proj 1 σ)
  have p : Proof Δ (.eq (.app (.proj 2) σ) (cons w x)) := .equation (.proj 2 σ)
  exact (binaryComp (Uniform.compile c) _ _ σ p (pairAt l r)).eqTrans
    (TreeScan.Travel.Inputs.Test.termEq _ c)

def specialize {A : Formula 5} (q : QuantifierFree A) (c : Term 2)
    (h : Proof [] (A.subst (inputs (.var 0) (.var 1) c))) (w x a i : Term n) :
    Proof Δ (A.subst (args w x a i (.ternary (programFor c) a i (cons w x)))) := by
  let σ := slots (cons w x) (cons a i)
  have raw := closed (Δ := Δ) σ h
  rw [formulaComp,inputSub] at raw
  have v := transport q (packInputs w x a i (c.subst σ)) raw
  refine transport q ?_ v
  intro k
  refine Fin.cases (.refl w) (fun k => ?_) k
  refine Fin.cases (.refl x) (fun k => ?_) k
  refine Fin.cases (.refl a) (fun k => ?_) k
  refine Fin.cases (.refl i) (fun k => ?_) k
  exact Fin.cases (programEq c w x a i).symmEq (fun i => Fin.elim0 i) k

end Compiler
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode