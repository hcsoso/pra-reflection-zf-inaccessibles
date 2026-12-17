import TimeTravelZF.CounterBoundParameters
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Evaluation
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger.Seal.Back.Uniform
variable {g b q w : Term n} {xs : List (Term n)} {P Q : Formula n}

open Template
variable {ρ : Rename.Slots n} {Γ Ω : List Pattern} {A : Pattern}

namespace Graph
open Extension
namespace Bounded
open Graph.Trace
variable {m : Nat} {i j : Term n}

namespace Parameters
variable {k : Nat} {h : Term n} {δ : Signed.Formula}

variable {C : Program (m+1)} {σ : Fin m → Term n} {ys : List (Term m)}

def side (C : Program (m+1)) (ys : List (Term m)) (δ : Signed.Formula)
    (σ : Fin m → Term n) (p d g : Term n) :=
  Formula.conj (Search.found C σ p).neg
    (.conj (Internal.lower d (.numeral (ys.length+2)))
    (.conj (present g (Numerals.omegaAt (ys.length+1)))
    (.conj (present g (matrixCode (ys.length+1) δ)) (record g 1 (ys.map (Term.subst σ))))))

theorem plain (C : Program (m+1)) (ys : List (Term m)) (δ : Signed.Formula)
    (σ : Fin m → Term n) (p d g : Term n) : QuantifierFree (side C ys δ σ p d g) :=
  .conj (.imp (.imp (.eq _ _) .falsum) .falsum)
    (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (free _ _ _))))

theorem subSide (C : Program (m+1)) (ys : List (Term m)) (δ : Signed.Formula)
    (τ : Fin n → Term k) (σ : Fin m → Term n) (p d g : Term n) :
    (side C ys δ σ p d g).subst τ =
      side C ys δ (fun j => (σ j).subst τ) (p.subst τ) (d.subst τ) (g.subst τ) := by
  simp only [side,Search.found,nonzeroTerm,Formula.neg,Formula.subst,Internal.lower,present,
    Term.subst_binary,Term.subst_zero,Term.subst_one,Search.subScan,Numerals.substLit,subOmega,
    subMatrix,substRecord,List.map_map,Function.comp_def,Specialize.termComp]

def transfer (f : ∀ a, Proof Δ (present g a) → Proof Δ (present h a))
    (u : Proof Δ (side C ys δ σ p d g)) :
    Proof Δ (side C ys δ σ p d h) := by
  have r := Proof.conjRight u
  have s := Proof.conjRight r
  have v := Proof.conjRight s
  exact .conjIntro (.conjLeft u) (.conjIntro (.conjLeft r) (.conjIntro (f _ (.conjLeft s))
    (.conjIntro (f _ (.conjLeft v)) (move f (.conjRight v)))))

def frame (C : Program (m+1)) (ys : List (Term m)) (δ : Signed.Formula)
    (q t : Term (m+1)) : ScanFrame m where
  code := q
  cost := t
  side := side C ys δ
  plain := plain C ys δ
  subst := subSide C ys δ
  cover u j e := cover (k := ys.length+2) (.conjLeft (.conjRight u)) j (by omega)
  move e := transfer (fun _ => memTransport e (.refl _))
  push _ := transfer (fun _ h => presentTail _ (presentTail _ (presentTail _ h)))

end Parameters
end Bounded
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
