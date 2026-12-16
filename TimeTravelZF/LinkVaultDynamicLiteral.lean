import TimeTravelZF.LinkVaultDynamicEval

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Dynamic
open Library.Partial.Walk
variable {src : Bool} {R : Formula n}
open Library.Partial
variable {ys zs : Fin 3 → Term n} {P Q : Program 3}
namespace Number
open Library
def recode (eq : Proof Δ (.eq f g)) (ok : Proof Δ (claim g w)) : Proof Δ (claim f w) :=
  (mapTwo Partial.closeCode eq (.refl _)).eqTrans (ok.eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo numberValue eq.symmEq (.refl _))))

def establish (ih : Proof Δ (below w f)) : Proof Δ (claim f w) := by
  refine casesOf (P := .eq f .zero) (Q := nonzeroTerm f) (.impIntro (.logical (.premise .zero))) ?_ ?_
  · exact recode assumeEq (empty _)
  · have live : Proof (nonzeroTerm f :: Δ) (nonzeroTerm f) := branchAssumption _
    have e := (PairRange.nonempty live).symmEq.eqTrans
      (mapTwo .nodeCode (.refl _) (PairRange.allPairs _).symmEq)
    exact recode e (nonempty ((mapTwo (Inputs.check test) e.symmEq (.refl _)).eqTrans (PRA.under _ ih)))

def next (ih : Proof Δ (below w i)) : Proof Δ (below w (.unary .succ i)) := by
  have h := establish ih
  rw [← inst] at h
  exact (Inputs.yes ((Test.correct _ free).give h)).eqTrans ih

def all (w i : Term n) : Proof Δ (below w i) := by
  let A := passes test (.var 0) (rise w)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty test w
    · simp only [A,passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (next (w := rise w) (i := .var 0) assumeEq)
  unfold below passes bad
  simpa only [A,passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def literal (w f : Term n) :
    Proof Δ (.eq (Partial.project 0 w f) (tagTerm 0 (.binary numberAt w f))) :=
  (establish (all (Env.nums w) f)).eqTrans (mapTwo .nodeCode (.refl _) (Env.numberEq _ _).symmEq)
end Number
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
