import TimeTravelZF.GraphPosition

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Birth
open Script.Scan Grid
variable {s N g h x y t a b c d i j r u v : Term n}

def sizeLive (h : Proof Δ (nonzeroTerm (size g))) : Proof Δ (nonzeroTerm g) :=
  .impIntro (.impElim (PRA.under _ h) ((mapOne Lists.size assumeEq).eqTrans sizeNil))

def popCat (h : Proof Δ (nonzeroTerm g)) (b : Term n) :
    Proof Δ (.eq (pop (cat g b)) (cat (pop g) b)) := by
  have cell := (PairRange.nonempty h).symmEq
  have l := (mapTwo Lists.append cell (.refl b)).eqTrans (catCons (hd g) (tl g) b)
  have r := (popMap cell).eqTrans (popNode (hd g) (tl g))
  exact (popMap l).eqTrans ((popNode _ _).eqTrans (mapTwo Lists.append r (.refl _)).symmEq)

def unchanged (g b i : Term n) :=
  Formula.imp (Internal.lower (size g) i) (.eq (drop i (cat g b)) (cat (drop i g) b))

def next (g b i : Term n) : Proof Δ (.imp (unchanged g b i) (unchanged g b (.unary .succ i))) := by
  let Γ := Internal.lower (size g) (.unary .succ i) :: unchanged g b i :: Δ
  have hi : Proof Γ (Internal.lower (size g) (.unary .succ i)) := assumeEq
  have ih : Proof Γ (unchanged g b i) := .logical (.premise (.succ .zero))
  have live := sizeLive (liveEq (dropSize g i).symmEq (diffLive hi))
  have e := Proof.impElim ih (withinPrev hi)
  exact .impIntro (.impIntro ((dropNext _ _).eqTrans ((popMap e).eqTrans
    ((popCat live b).eqTrans (mapTwo Lists.append (dropNext _ _).symmEq (.refl _))))))

def before (g b i : Term n) : Proof Δ (unchanged g b i) := by
  let A := unchanged (rise g) (rise b) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,unchanged,Internal.lower,drop,cat,size,Formula.instantiate,Formula.subst,
        Term.subst_binary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro ((dropZero _).eqTrans (mapTwo Lists.append (dropZero _).symmEq (.refl _)))
    · simp only [A,unchanged,Internal.lower,drop,cat,size,atSuccessor,Formula.subst,
        Term.subst_binary,Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact next _ _ _
  simpa only [A,unchanged,Internal.lower,drop,cat,size,Formula.instantiate,Formula.subst,
    Term.subst_binary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def old (b : Term n) (p : Proof Δ (slot g i x)) : Proof Δ (slot (cat g b) i x) := by
  have e := Proof.impElim (before g b i) (withinPrev (inside p))
  exact cellSlot (e.eqTrans ((mapTwo Lists.append (slotCell p) (.refl _)).eqTrans (catCons _ _ _)))

def keep (b : Term n) (p : Proof Δ (slot g i x)) : Proof Δ (slot (snoc g b) i x) :=
  (mapTwo Lists.lookup (extendEq _ _) (.refl _)).eqTrans (old _ p)

def length (g x : Term n) : Proof Δ (.eq (size (snoc g x)) (.unary .succ (size g))) :=
  .conjLeft (endLaw.prove endRules g x .zero)

def last (g x : Term n) : Proof Δ (slot (snoc g x) (size g) x) :=
  .conjRight (endLaw.prove endRules g x .zero)

def rangeNext (i : Term n) :
    Proof Δ (.eq (indices (.unary .succ i)) (snoc (indices i) i)) :=
  (indicesNext i).eqTrans (extendEq _ _).symmEq

def rangeSize (i : Term n) : Proof Δ (.eq (size (indices i)) i) := by
  let l := size (indices (.var 0 : Term (n+1)))
  have h : Proof Δ ((Formula.eq l (.var 0)).instantiate i) := by
    refine eqInd l (.var 0) i ?_ ?_
    · simp only [l,size,indices,Formula.instantiate,Formula.subst,Term.subst_unary,Term.subst,Fin.cases_zero]
      have e : Proof Δ (.eq (indices .zero) .zero) := .equation (.recZero (.zero 0) addLast Fin.elim0)
      exact (mapOne Lists.size e).eqTrans sizeNil
    · simp only [l,size,indices,atSuccessor,Formula.subst,Term.subst_unary,Term.subst,Fin.cases_zero]
      exact (mapOne Lists.size (rangeNext _)).eqTrans
        ((length _ _).eqTrans (mapOne .succ assumeEq))
  simpa only [l,size,indices,Formula.instantiate,Formula.subst,Term.subst_unary,Term.subst,
    Fin.cases_zero] using h

end TreeScan.Travel.Birth

end TimeTravelZF.Aux.Replay.Numeric.Internal
