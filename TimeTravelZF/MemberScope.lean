import TimeTravelZF.CutConstructor

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan

/-- The scope guard for a new premise is forced by membership in the
old context. Follow a hypothetical unscoped member down the list. -/
def badScope (g d a : Term n) :=
  Formula.conj (present g a) (.conj (inScope d g) (.eq (.binary scopedZF d a) .zero))

def scopeWalk (g d a i : Term n) :=
  Formula.conj (badScope (after g i) d a) (Internal.lower (.binary .sub g i) (after g i))

def loseHead {g d a t : Term n} (bad : Proof Δ (badScope g d a))
    (next : Proof Δ (.eq t (tl g))) : Proof Δ (badScope t d a) := by
  have mem := Proof.conjLeft bad
  have rest := Proof.conjRight bad
  have cell := (mapTwo .nodeCode (.refl (hd g)) next).eqTrans (PairRange.nonempty (memLive mem))
  have both := scopeSplit (d := d) (x := hd g) (l := t)
    (liveEq (mapTwo contextScope cell.symmEq (.refl d)) (.conjLeft rest))
  refine memberCases (h := hd g) (g := t) (memTransport cell (.refl _) mem) ?_ ?_
  · refine .impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft both)) ?_))
    exact (mapTwo scopedZF (.refl d) assumeEq).eqTrans (PRA.under _ (Proof.conjRight rest))
  · exact .impIntro (.conjIntro assumeEq (PRA.under _ (.conjIntro (.conjRight both) (.conjRight rest))))

def scopeStart (g d a : Term n) (bad : Proof Δ (badScope g d a)) :
    Proof Δ (scopeWalk g d a .zero) := by
  have eq := walkZero (Δ := Δ) headP g
  have h := Proof.conjRight bad
  exact .conjIntro (.conjIntro (memTransport eq (.refl _) (.conjLeft bad))
    (.conjIntro (liveEq (mapTwo contextScope eq.symmEq (.refl d)) (.conjLeft h))
      (.conjRight h))) (startFit g)

def scopeNext (g d a i : Term n) (h : Proof Δ (scopeWalk g d a i)) :
    Proof Δ (scopeWalk g d a (.unary .succ i)) := by
  have step := (walkSucc headP i g (Δ := Δ)).eqTrans
    (unaryComp .rightCode .pred (Fin.cases (after g i) Fin.elim0) (.refl _))
  have bad := Proof.conjLeft h
  exact .conjIntro (loseHead bad step)
    (nextFit g i (memLive (Proof.conjLeft bad)) (.conjRight h))

def scopeEnd (g d a : Term n) (bad : Proof Δ (badScope g d a)) :
    Proof Δ (scopeWalk g d a g) := by
  let A := scopeWalk (rise g) (rise d) (rise a) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.conj (.conj (.eq _ _) (.conj (.imp (.eq _ _) .falsum) (.eq _ _)))
      (.eq _ _)) ?_ ?_
    · simp only [A,scopeWalk,badScope,present,inScope,nonzeroTerm,after,Internal.lower,Formula.neg,
        Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_one,Term.subst_zero,
        dropRise,Term.subst,Fin.cases_zero]
      exact scopeStart g d a bad
    · simp only [A,scopeWalk,badScope,present,inScope,nonzeroTerm,after,Internal.lower,Formula.neg,
        atSuccessor,Formula.subst,Term.subst_binary,Term.subst_one,Term.subst_zero,
        stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (scopeNext (rise g) (rise d) (rise a) (.var 0) (.logical (.premise .zero)))
  simpa only [A,scopeWalk,badScope,present,inScope,nonzeroTerm,after,Internal.lower,Formula.neg,
    Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_one,Term.subst_zero,
    dropRise,Term.subst,Fin.cases_zero] using Proof.allElim g h

def memberScope {g d a : Term n} (scope : Proof Δ (inScope d g)) (mem : Proof Δ (present g a)) :
    Proof Δ (nonzeroTerm (.binary scopedZF d a)) := by
  refine .impIntro ?_
  have h := scopeEnd g d a (.conjIntro (PRA.under _ mem) (.conjIntro (PRA.under _ scope) assumeEq))
  exact .absurd (.impElim (memLive (Proof.conjLeft (Proof.conjLeft h)))
    (finalZero g (Proof.conjRight h)))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
