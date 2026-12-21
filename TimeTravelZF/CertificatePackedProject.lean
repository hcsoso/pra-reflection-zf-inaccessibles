import TimeTravelZF.CertificatePackedVector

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
variable {m j : Nat} {σ τ : Fin m → Term n}
set_option maxHeartbeats 1800000

def single (x : Term n) : Fin 1 → Term n := Fin.cases x Fin.elim0

def programFor (t : Term m) : Program 1 := Test.term (t.subst (read (.var (n := 1) 0) m))
def guardFor (A : Formula m) : Program 1 := Test.code (A.subst (read (.var (n := 1) 0) m))

def project (t : Term m) (x : Term n) :
    Proof Δ (.eq (.unary (programFor t) x) (t.subst (read x m))) := by
  have h := Test.termEq (Δ := Δ) (single x) (t.subst (read (.var 0) m))
  rw [termComp,subRead] at h
  exact h

def recover (t : Term m) (v : Fin m → Term n) :
    Proof Δ (.eq (.unary (programFor t) (pack v)) (t.subst v)) :=
  (project t _).eqTrans ((unpack v).term t)

theorem freeSub {A : Formula m} (q : QuantifierFree A) (σ : Fin m → Term n) :
    QuantifierFree (A.subst σ) := by
  induction q with
  | falsum => exact .falsum
  | eq => exact .eq _ _
  | imp _ _ ih jh => exact .imp ih jh
  | conj _ _ ih jh => exact .conj ih jh

def inspect {A : Formula m} (q : QuantifierFree A) (x : Term n)
    (h : Proof Δ (.eq (.unary (guardFor A) x) .one)) : Proof Δ (A.subst (read x m)) := by
  have p := (Test.correct (single x) (freeSub q (read (.var 0) m))).take h
  rw [formulaComp,subRead] at p
  exact p

def certify {A : Formula m} (q : QuantifierFree A) (x : Term n)
    (h : Proof Δ (A.subst (read x m))) : Proof Δ (.eq (.unary (guardFor A) x) .one) := by
  apply (Test.correct (single x) (freeSub q (read (.var 0) m))).give
  rw [formulaComp,subRead]
  exact h

def admit {A : Formula m} (q : QuantifierFree A) (v : Fin m → Term n)
    (h : Proof Δ (A.subst v)) : Proof Δ (.eq (.unary (guardFor A) (pack v)) .one) :=
  certify q _ ((unpack v).symm.formula q h)

end Vector
end Packed
end TimeTravelZF.Arithmetic.Certificate.PathFold