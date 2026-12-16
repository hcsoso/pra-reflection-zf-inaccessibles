import TimeTravelZF.LinkVaultSpecialSupportCheckSourceWeightCases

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
namespace Special
variable {frame deps kind key : Term n}
namespace Support
open Birth
namespace Check
namespace Origin
variable {labels shelf zs : Term n}
namespace Weight
open ZF.Bisimulation
variable {op : Program 2}
def redirect (eq : Proof Δ (.eq f h)) (ok : Proof Δ (sameGrade op h r k)) :
    Proof Δ (sameGrade op f r k) :=
  (congr eq).eqTrans (Proof.eqTrans ok (congr
    (mapTwo (paramCourse (Renaming.step op)) (mapTwo .pairCode eq.symmEq (.refl r)) (.refl k))))

def step (ih : Proof Δ (below op k (pair f r))) (fit : Proof Δ (Internal.lower r f))
    (sc : Proof Δ (fitsAt d f)) : Proof Δ (sameGrade op f r k) := by
  refine byFormula sc ?_
  intro j lt
  refine .impIntro ?_
  have eq : Proof (Formula.eq f (tagTerm j (tl f)) :: Δ) (.eq f (tagTerm j (tl f))) := assumeEq
  have shift {h : Term n} (e : Proof (Formula.eq f (tagTerm j (tl f)) :: Δ) (.eq f h)) :=
    (mapTwo (Inputs.check (test op)) (mapTwo .pairCode e.symmEq (.refl r)) (.refl k)).eqTrans
      (PRA.under _ ih)
  have room := replaceBound (.refl _) eq (PRA.under _ fit)
  have scope := liveEq (mapTwo scopedZF (.refl d) eq) (PRA.under _ sc)
  match j with
  | 0 => exact redirect (eq.eqTrans (syntaxPair _ _)) (atom op 0 (by decide) _ _ r k)
  | 1 => exact redirect (eq.eqTrans (syntaxPair _ _)) (atom op 1 (by decide) _ _ r k)
  | 2 => exact redirect eq (negative (shift eq) room scope)
  | 3 =>
    have e := syntaxPair (Δ := Formula.eq f (tagTerm 3 (tl f)) :: Δ) 3 (tl f)
    exact redirect (eq.eqTrans e) (joined (shift (eq.eqTrans e)) (replaceBound (.refl _) e room)
      (liveEq (mapTwo scopedZF (.refl _) e) scope))
  | 4 => exact redirect eq (quantified (shift eq) room scope)
  | j+5 => exact False.elim (by omega)

def establish (ih : Proof Δ (below op k (pair f r))) : Proof Δ (claim op f r k) :=
  .impIntro (.impIntro (step (PRA.under _ (PRA.under _ ih)) (PRA.under _ assumeEq)
    (branchAssumption _)))

def next (ih : Proof Δ (below op k i)) : Proof Δ (below op k (.unary .succ i)) :=
  advance ih (establish ((mapTwo (Inputs.check (test op)) (PairRange.allPairs i) (.refl k)).eqTrans ih))

def all (op : Program 2) (k i : Term n) : Proof Δ (below op k i) := by
  let A := passes (test op) (.var 0) (rise k)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty (test op) k
    · simp only [A,passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (next (op := op) (k := rise k) (i := .var 0) assumeEq)
  unfold below passes bad
  simpa only [A,passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h


def matrix (op : Program 2) (sc : Proof Δ (fitsAt d f)) :
    Proof Δ (.eq (weight f) (Denials.rank (.unary (TriggerKeys.matrix op) f))) := by
  let ys : Fin 1 → Term n := Fin.cases f Fin.elim0
  have e := (binaryComp (Δ := Δ) (formulaRename op) (.proj 0) (.zero 1) ys
    (.equation (.proj 0 ys)) (.equation (.zero ys))).eqTrans (Rename.launch _ _ _)
  have root := earlier (all op (Rename.key f .zero) (.unary .succ (pair f f))) (withinSelf _)
    (withinSelf _) sc
  exact Proof.eqTrans root (mapOne gradeCode (unaryComp TriggerKeys.embedCode _ ys e)).symmEq

def credit (op : Program 2) (sc : Proof Δ (fitsAt d f))
    (h : Proof Δ (Internal.lower N (inc (inc (required (.unary (TriggerKeys.matrix op) f)))))) :
    Proof Δ (Internal.lower N (charge f)) :=
  replaceBound (.refl _) (mapOne .succ (mapOne .succ (mapOne .succ (matrix op sc)))).symmEq h
end Weight
end Origin
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
