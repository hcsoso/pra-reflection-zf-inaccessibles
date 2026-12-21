import TimeTravelZF.CertificateFoldEngine
import TimeTravelZF.CertificateRouteCompile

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

namespace Vector
variable {m j : Nat}
set_option maxHeartbeats 1800000

def pack : {m : Nat} → (Fin m → Term n) → Term n
  | 0, _ => .zero
  | m+1, v => pair (v 0) (pack (m := m) (fun i => v i.succ))

def read (x : Term n) : (m : Nat) → Fin m → Term n
  | 0 => Fin.elim0
  | m+1 => Fin.cases (fst x) (read (snd x) m)

theorem subPack (v : Fin m → Term n) (u : Fin n → Term j) :
    (pack v).subst u = pack (fun i => (v i).subst u) := by
  induction m with
  | zero => exact Term.subst_zero _
  | succ m ih =>
    rw [pack,pack,pair,Term.subst_binary,ih]
    rfl

theorem subRead (x : Term n) (u : Fin n → Term j) (m : Nat) :
    (fun i => (read x m i).subst u) = read (x.subst u) m := by
  induction m generalizing x with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    funext i
    cases i using Fin.cases with
    | zero => exact Term.subst_unary _ _ _
    | succ i =>
      have h := congrFun (ih (snd x)) i
      rw [snd,Term.subst_unary] at h
      exact h

def Equal (Δ : List (Formula n)) (σ τ : Fin m → Term n) :=
  ∀ i, Proof Δ (.eq (σ i) (τ i))

def readEq (e : Proof Δ (.eq x y)) (m : Nat) : Equal Δ (read x m) (read y m) := by
  induction m generalizing x y with
  | zero => exact fun i => Fin.elim0 i
  | succ m ih => exact fun i => Fin.cases (mapOne .leftCode e) (ih (mapOne .rightCode e)) i

def unpack (v : Fin m → Term n) : Equal Δ (read (pack v) m) v := by
  induction m with
  | zero => exact fun i => Fin.elim0 i
  | succ m ih =>
    let tail : Fin m → Term n := fun i => v i.succ
    have h := readEq (Δ := Δ) (pairFields.right (v 0) (pack tail)) m
    intro i
    exact Fin.cases (pairFields.left (v 0) (pack tail))
      (fun j => (h j).eqTrans (ih tail j)) i

variable {σ τ : Fin m → Term n}

def Equal.term (h : Equal Δ σ τ) (t : Term m) :
    Proof Δ (.eq (t.subst σ) (t.subst τ)) :=
  (Test.termEq σ t).symmEq.eqTrans ((Proof.replaceArgs (.refl _) h).eqTrans (Test.termEq τ t))

def Equal.formula (h : Equal Δ σ τ) {A : Formula m} (q : QuantifierFree A)
    (p : Proof Δ (A.subst σ)) : Proof Δ (A.subst τ) :=
  AnswerCode.Route.Compiler.transport q h p

def Equal.symm (h : Equal Δ σ τ) : Equal Δ τ σ := fun i => (h i).symmEq

end Vector
end Packed
end TimeTravelZF.Arithmetic.Certificate.PathFold