import TimeTravelZF.CounterBoundProgram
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

open Numerals (moveContext moveScript)

/-- The side condition records the fixed parameters, the matrix at
the candidate and the arithmetic evidence that the search failed.
It is independent of the decreasing index. -/
structure ScanFrame (m : Nat) where
  code : Term (m+1)
  cost : Term (m+1)
  side : {n : Nat} → (Fin m → Term n) → Term n → Term n → Term n → Formula n
  plain : ∀ {n} (σ : Fin m → Term n) (p d g : Term n), QuantifierFree (side σ p d g)
  subst : ∀ {n k} (τ : Fin n → Term k) (σ : Fin m → Term n) (p d g : Term n),
    (side σ p d g).subst τ = side (fun j => (σ j).subst τ) (p.subst τ) (d.subst τ) (g.subst τ)
  cover : ∀ {n} {Δ : List (Formula n)} {σ : Fin m → Term n} {p d g : Term n},
    Proof Δ (side σ p d g) → Clauses.Covers Δ d 1 Term.numeral
  move : ∀ {n} {Δ : List (Formula n)} {σ : Fin m → Term n} {p d g h : Term n},
    Proof Δ (.eq h g) → Proof Δ (side σ p d g) → Proof Δ (side σ p d h)
  push : ∀ {n} {Δ : List (Formula n)} {σ : Fin m → Term n} {p d g : Term n} (i : Term n),
    Proof Δ (side σ p d g) → Proof Δ (side σ p d (deeper i g))

structure ScanData (m : Nat) extends ScanFrame m where
  child : ∀ {n} {Δ : List (Formula n)} {σ : Fin m → Term n} {p d g i : Term n} (b : Term n),
    Proof Δ (toScanFrame.side σ p d g) → Proof Δ (Internal.lower p (.unary .succ i)) →
    Proof Δ (inScope d (TreeScan.push (test i) g)) →
    Proof Δ (present (TreeScan.push (test i) g) (Numerals.num i)) →
    Proof Δ (segment (call toScanFrame.code σ i) d (TreeScan.push (test i) g) b (call toScanFrame.cost σ i))

namespace ScanFrame
variable (S : ScanFrame m) {σ : Fin m → Term n} {r : Term n}

def AtIndex (σ : Fin m → Term n) (i : Term n) :=
  ∀ {Δ : List (Formula n)} {p d g : Term n} (b : Term n),
    Proof Δ (S.side σ p d g) → Proof Δ (Internal.lower p (.unary .succ i)) →
    Proof Δ (inScope d (TreeScan.push (test i) g)) →
    Proof Δ (present (TreeScan.push (test i) g) (Numerals.num i)) →
    Proof Δ (segment (call S.code σ i) d (TreeScan.push (test i) g) b (call S.cost σ i))

def conditions (σ : Fin m → Term n) (p d g i : Term n) :=
  Formula.conj (Internal.lower p i) (.conj (S.side σ p d g)
    (.conj (inScope d g) (present g (below i))))

def claim (σ : Fin m → Term n) (p d g b i : Term n) :=
  Formula.imp (S.conditions σ p d (here p g i) i)
    (segment (script S.code σ i) d (here p g i) b (total S.cost σ i))

theorem free (σ : Fin m → Term n) (p d g b i : Term n) :
    QuantifierFree (S.claim σ p d g b i) :=
  .imp (.conj (.eq _ _) (.conj (S.plain _ _ _ _) (.conj (.imp (.eq _ _) .falsum) (.eq _ _))))
    (segmentQF _ _ _ _ _)

def transport (e : Proof Δ (.eq r g)) (ok : Proof Δ (S.conditions σ p d g i)) :
    Proof Δ (S.conditions σ p d r i) := by
  have ctx := Proof.conjRight (.conjRight ok)
  exact .conjIntro (.conjLeft ok) (.conjIntro (S.move e (.conjLeft (.conjRight ok))) (.conjIntro
    (liveEq (mapTwo contextScope e.symmEq (.refl d)) (.conjLeft ctx))
    (memTransport e (.refl _) (.conjRight ctx))))

def previous (h : Proof Δ (S.conditions σ p d g (.unary .succ i))) :
    Proof Δ (S.conditions σ p d (deeper i g) i) := by
  have side := Proof.conjLeft (.conjRight h)
  have cov := S.cover side
  have a := Pattern.scope (m := 1) (slots i) (belowAt 0) (by decide) cov
  have f := Pattern.scope (m := 1) (slots i) hit (by decide) cov
  have sc := Proof.conjLeft (.conjRight (.conjRight h))
  exact .conjIntro (withinPrev (.conjLeft h)) (.conjIntro (S.push i side)
    (.conjIntro (scopeCons a (scopeCons (negateFit (negateFit a)) (scopeCons (negateFit f) sc)))
      (presentHead _ _)))

def firstCase (σ : Fin m → Term n) (p d g b : Term n) : Proof Δ (S.claim σ p d g b .zero) := by
  let P := S.conditions σ p d (here p g .zero) .zero
  have h : Proof (P :: Δ) P := .logical (.premise .zero)
  have ctx := Proof.conjRight (.conjRight h)
  have sub := baseRun b (S.cover (.conjLeft (.conjRight h))) (.conjLeft ctx) (.conjRight ctx)
  exact .impIntro (moveScript (firstScript S.code σ).symmEq (moveLength (firstTotal S.cost σ).symmEq sub))

def nextCase (child : S.AtIndex σ i) (ih : Proof Δ (S.claim σ p d g b i)) :
    Proof Δ (S.claim σ p d g b (.unary .succ i)) := by
  let P := S.conditions σ p d (here p g (.unary .succ i)) (.unary .succ i)
  have h : Proof (P :: Δ) P := .logical (.premise .zero)
  have e := levelEq g (Proof.conjLeft h)
  have sub := moveContext e (Proof.impElim (PRA.under P ih) (S.transport e (S.previous h)))
  have side := Proof.conjLeft (.conjRight h)
  have ctx := Proof.conjRight (.conjRight h)
  have run := growRun (S.cover side) (.conjLeft ctx) (.conjRight ctx)
    (fun b' => child b' side (.conjLeft h)) sub
  exact .impIntro (moveScript (nextScript S.code σ i).symmEq
    (moveLength (nextTotal S.cost σ i).symmEq run))

end ScanFrame
end Bounded
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
