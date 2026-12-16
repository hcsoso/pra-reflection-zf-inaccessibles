import TimeTravelZF.TripAgreementFusionGuard

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Fusion
open Library Library.Partial Lowering
open Inputs
open Inputs.Archive.Links.Cert.Vault.Dynamic (Across two)
variable {ys zs : Fin 3 → Term n} {P Q : Program 3}
namespace Form
open Inputs.Archive.Links.Cert.Vault
variable {mode : Bool}

variable {R : Formula n}

def finite (j : Nat) (lt : Proof Δ (upper k (.numeral j)))
    (small : ∀ i : Nat, i < j → Proof Δ (.imp (.eq k (.numeral i)) R)) :
    Proof Δ R := by
  induction j generalizing Δ with
  | zero => exact .absurd (Occurrence.incompatible (fitOfGap (zeroAdd k)) lt)
  | succ j ih =>
    refine casesOf (P := Internal.lower k (.numeral j)) (Q := upper k (.numeral j))
      (Internal.compare _ _) ?_ ?_
    · exact .impElim (PRA.under _ (small j (Nat.lt_succ_self j)))
        (PairRange.antisymm assumeEq (Inst.strip (PairRange.strictBound (PRA.under _ lt))))
    · exact ih assumeEq (fun i l => PRA.under _ (small i (Nat.lt_succ_of_lt l)))

def small (j : Nat) (lt : j < 11) (h : Ready Δ (joinCode j a b) r u x) :
    Proof Δ (goal (joinCode j a b) (Rename.depth u r) (snd u) x) := by
  by_cases low : j < 5
  · exact atom j low _ _ _ _
  by_cases row5 : j = 5
  · subst j
    exact row _ _ _ _
  by_cases ar : j = 6 ∨ j = 7
  · exact arithmetic j ar _ _ _ _ _
  by_cases both9 : j = 9
  · subst j
    exact both (h.child (leftSmaller _ _ _)) (h.child (rightSmaller _ _ _))
  exact oneChild j (by omega) (h.child (bodySmaller _ _))

def nonempty (h : Ready Δ (node k a b) r u x) :
    Proof Δ (goal (node k a b) (Rename.depth u r) (snd u) x) := by
  refine casesOf (P := Internal.lower k (.numeral 11)) (Q := upper k (.numeral 11))
    (Internal.compare _ _) ?_ ?_
  · exact descend assumeEq ((h.under _).binder (bodySmaller _ _))
  · refine finite 11 assumeEq ?_
    intro j lt
    let A := Formula.eq k (.numeral j)
    have e : Proof (A :: upper k (.numeral 11) :: Δ) (.eq (node k a b) (joinCode j a b)) :=
      mapTwo .nodeCode assumeEq (.refl _)
    exact .impIntro (transfer e (small j lt (((h.under _).under A).recode e)))

def establish (h : Ready Δ f r u x) :
    Proof Δ (goal f (Rename.depth u r) (snd u) x) := by
  refine casesOf (P := .eq f .zero) (Q := nonzeroTerm f) (.impIntro (.logical (.premise .zero))) ?_ ?_
  · exact transfer assumeEq (zero _ _ _)
  · have live : Proof (nonzeroTerm f :: Δ) (nonzeroTerm f) := .logical (.premise .zero)
    have e := (PairRange.nonempty live).symmEq.eqTrans
      (mapTwo .nodeCode (.refl _) (PairRange.allPairs _).symmEq)
    exact transfer e (nonempty ((h.under _).recode e))
end Form
end Fusion

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
