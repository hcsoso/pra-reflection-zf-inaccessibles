import TimeTravelZF.CertificatePackedHandlers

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

open Template (HistoryRow)
open HistoryInduction (Language)



open ClaimCode.Path.ArithmeticRead.Logic.Atomic (hd tl lhsAt rhsAt parts tagLimit)
open ClaimCode.Operand.Compare (same smaller)
open Descent (bump bumpNext bumpZero)
open Script.Scan (needLive nonzeroTerm)
open ArityProgram (formulaArity)

namespace Table
variable {T : Table} {req l r u v : Term 2} {Ξ : List (Formula 2)}

namespace Handlers
variable (H : Handlers T req l r)

def node (m t : Term 2) : T.Handles req l r (cons m t) := by
  refine dispatch 0 m t (H.atomic t) ?_
  refine dispatch 1 _ t (H.negative t) ?_
  refine dispatch 2 _ t ?_ ?_
  · intro Γ frame e
    exact H.both (fst t) (snd t) frame
      (e.eqTrans (mapTwo .nodeCode (.refl _) (PairRange.allPairs t).symmEq))
  refine dispatch 3 _ t (H.binder t) ?_
  intro Γ frame e
  exact ⟨.zero,.absurd (.impElim (needLive (H.atShape frame e))
    (Bounds.overflow Bounds.formRows _ t))⟩

def assemble (frame : Frame T Ξ (.var 0) req l r) : T.Output req Ξ := by
  have nz : Proof Ξ (nonzeroTerm (subject req)) :=
    .impIntro (.impElim (PRA.under _ (needLive (H.scope frame)))
      ((mapOne formulaArity (.logical (.premise .zero))).eqTrans (Bounds.nullEq Bounds.formRows)))
  exact H.node (hd (subject req)) (tl (subject req)) frame (PairRange.nonempty nz).symmEq

end Handlers

def generated (H : Handlers T request first last) : T.step := H.assemble T.initial

end Table
end Packed
end TimeTravelZF.Arithmetic.Certificate.PathFold