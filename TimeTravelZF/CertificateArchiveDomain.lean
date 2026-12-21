import TimeTravelZF.CertificateArchiveVector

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


namespace Archive
variable {k : Nat} {u : Fin 23 → Term n} {v : Fin 27 → Term n} {q : Fin 4 → Term n}

def domain (k : Nat) (v : Fin 27 → Term n) :=
  Formula.conj (guard k (initial v)) (expressions (v 2) (extra v))

def test (k : Nat) := domain k (Term.var (n := 27))
def program (k : Nat) := guardFor (test k)

theorem subDomain (k : Nat) (v : Fin 27 → Term n) : (test k).subst v = domain k v := by
  unfold test domain
  rw [Formula.subst,← subGuard,formulaComp,subGuard,subExpressions]
  rfl

theorem freeDomain (k : Nat) : QuantifierFree (test k) := by
  unfold test domain
  refine .conj ?_ (freeExpressions _ _)
  rw [← subGuard]
  exact freeSub (freeGuard k) _

def valid (h : Proof Δ (domain k v)) :
    Proof Δ (.eq (.unary (program k) (pack v)) .one) := by
  apply admit (freeDomain k)
  rw [subDomain]
  exact h

def decode (h : Proof Δ (.eq (.unary (program k) x) .one))
    (eq : Equal Δ (read x 27) v) : Proof Δ (domain k v) := by
  rw [← subDomain]
  exact eq.formula (freeDomain k) (inspect (freeDomain k) x h)

def introPack (h : Proof Δ (guard k u)) (ok : ∀ j, Proof Δ (expression (u 2) (q j))) :
    Proof Δ (.eq (.unary (program k) (pack (extend u q))) .one) := by
  apply valid
  unfold domain
  rw [startEq,extraEq]
  exact .conjIntro h (collect q ok)

def splitPack (h : Proof Δ (.eq (.unary (program k) x) .one))
    (eq : Equal Δ (read x 27) (extend u q)) :
    Proof Δ (guard k u) × (∀ j, Proof Δ (expression (u 2) (q j))) := by
  have both := decode h eq
  unfold domain at both
  rw [startEq,extraEq] at both
  exact ⟨both.conjLeft,extract q both.conjRight⟩

end Archive
end Vector
end Packed
end TimeTravelZF.Arithmetic.Certificate.PathFold