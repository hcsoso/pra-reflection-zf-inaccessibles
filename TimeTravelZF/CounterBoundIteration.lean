import TimeTravelZF.CounterBoundInvariant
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

namespace ScanFrame
variable (S : ScanFrame m) {σ : Fin m → Term n}

theorem substClaim {k : Nat} (τ : Fin n → Term k) (σ : Fin m → Term n) (p d g b i : Term n) :
    (S.claim σ p d g b i).subst τ = S.claim (fun j => (σ j).subst τ)
      (p.subst τ) (d.subst τ) (g.subst τ) (b.subst τ) (i.subst τ) := by
  simp only [claim,conditions,here,path,Numerals.bundle,script,total,subIterate,segment,
    Counter.stack,Script.Scan.frame,TreeScan.push,inScope,present,Internal.lower,nonzeroTerm,
    Formula.neg,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,
    subBelow,S.subst]

def inductionProof (σ : Fin m → Term n)
    (child : S.AtIndex (fun j => rise (σ j)) (.var 0)) (p d g b : Term n) : Proof Δ (S.claim σ p d g b p) := by
  let A := S.claim (fun j => rise (σ j)) (rise p) (rise d) (rise g) (rise b) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (S.free _ _ _ _ _ _) ?_ ?_
    · simp only [A,Formula.instantiate,substClaim,dropRise,Term.subst,Fin.cases_zero]
      exact S.firstCase _ _ _ _ _
    · simp only [A,atSuccessor,substClaim,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (S.nextCase child (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,substClaim,dropRise,Term.subst,Fin.cases_zero]
    using Proof.allElim p all

def refute (child : S.AtIndex (fun j => rise (σ j)) (.var 0)) (b : Term n) (side : Proof Δ (S.side σ p d g)) (sc : Proof Δ (inScope d g))
    (h : Proof Δ (present g (below p))) :
    Proof Δ (segment (script S.code σ p) d g b (total S.cost σ p)) := by
  have ok : Proof Δ (S.conditions σ p d g p) :=
    .conjIntro (withinSelf _) (.conjIntro side (.conjIntro sc h))
  have e := root (Δ := Δ) p g
  exact Numerals.moveContext e (.impElim (S.inductionProof σ child _ _ _ _) (S.transport e ok))

end ScanFrame

namespace ScanData
variable (S : ScanData m) {σ : Fin m → Term n}

def inductionProof (σ : Fin m → Term n) (p d g b : Term n) :
    Proof Δ (S.toScanFrame.claim σ p d g b p) :=
  S.toScanFrame.inductionProof σ S.child p d g b

def refute (b : Term n) (side : Proof Δ (S.side σ p d g)) (sc : Proof Δ (inScope d g))
    (h : Proof Δ (present g (below p))) :
    Proof Δ (segment (script S.code σ p) d g b (total S.cost σ p)) :=
  S.toScanFrame.refute S.child b side sc h

end ScanData
end Bounded
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
