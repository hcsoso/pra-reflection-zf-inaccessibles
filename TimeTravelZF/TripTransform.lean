import TimeTravelZF.TripSuffix

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel
open Script.Scan Arithmetic.Program.Batch
variable {s N x z y t j a b c d u v w : Term n}
variable {xs : Fin 3 → Term n} {p q r : Program 3}

def mapped (f : Program 2) (g p : Term n) := Term.binary (Lists.transform f) g p
def mapStep (f : Program 2) : Program 3 :=
  nodeCode.apply₂ (f.apply₂ (.proj 0) (.proj 2)) (.proj 1)

def mappedNil (f : Program 2) (p : Term n) : Proof Δ (.eq (mapped f .zero p) .zero) :=
  (foldNil (.zero 1) (mapStep f) p).eqTrans (.equation (.zero _))

def mappedCons (f : Program 2) (x g p : Term n) :
    Proof Δ (.eq (mapped f (push x g) p) (push (.binary f x p) (mapped f g p))) := by
  let ys := input x (mapped f g p) p
  exact (foldCons (.zero 1) (mapStep f) x g p).eqTrans
    (binaryComp .nodeCode _ (.proj 1) ys
      (binaryComp f (.proj 0) (.proj 2) ys (.equation (.proj 0 ys)) (.equation (.proj 2 ys)))
      (.equation (.proj 1 ys)))

def popMapped (f : Program 2) (g p : Term n) :
    Proof Δ (.eq (pop (mapped f g p)) (mapped f (pop g) p)) := by
  refine Env.onList g ?_ ?_
  · have e : Proof (.eq g .zero :: Δ) (.eq g .zero) := assumeEq
    have z := mappedNil (Δ := .eq g .zero :: Δ) f p
    have l := (popMap ((mapTwo (Lists.transform f) e (.refl p)).eqTrans z)).eqTrans Env.popZero
    have r := (mapTwo (Lists.transform f) ((popMap e).eqTrans Env.popZero) (.refl p)).eqTrans z
    exact l.eqTrans r.symmEq
  · have e := PairRange.nonempty (Δ := nonzeroTerm g :: Δ) (x := g) (.logical (.premise .zero))
    have l := (mapTwo (Lists.transform f) e.symmEq (.refl p)).eqTrans (mappedCons f (hd g) (tl g) p)
    have r := (popMap e.symmEq).eqTrans (popNode (hd g) (tl g))
    exact (popMap l).eqTrans ((popNode _ _).eqTrans (mapTwo (Lists.transform f) r (.refl p)).symmEq)

def dropMapped (f : Program 2) (g p i : Term n) :
    Proof Δ (.eq (drop i (mapped f g p)) (mapped f (drop i g) p)) := by
  let l := drop (.var 0) (mapped f (rise g) (rise p))
  let r := mapped f (drop (.var 0) (rise g)) (rise p)
  have h : Proof Δ ((Formula.eq l r).instantiate i) := by
    refine eqInd l r i ?_ ?_
    · simp only [l,r,drop,mapped,Formula.instantiate,Formula.subst,Term.subst_binary,
        dropRise,Term.subst,Fin.cases_zero]
      exact (dropZero _).eqTrans (mapTwo (Lists.transform f) (dropZero _).symmEq (.refl _))
    · simp only [l,r,drop,mapped,atSuccessor,Formula.subst,Term.subst_binary,
        stepRise,Term.subst,Fin.cases_zero]
      exact (dropNext _ _).eqTrans ((popMap assumeEq).eqTrans
        ((popMapped f _ _).eqTrans (mapTwo (Lists.transform f) (dropNext _ _).symmEq (.refl _))))
  simpa only [l,r,drop,mapped,Formula.instantiate,Formula.subst,Term.subst_binary,
    dropRise,Term.subst,Fin.cases_zero] using h

def mappedSlot (f : Program 2) (p : Term n) (h : Proof Δ (slot a j b)) :
    Proof Δ (slot (mapped f a p) j (.binary f b p)) :=
  cellSlot ((dropMapped f a p j).eqTrans
    ((mapTwo (Lists.transform f) (slotCell h) (.refl _)).eqTrans (mappedCons f _ _ _)))

end TreeScan.Travel

end TimeTravelZF.Aux.Replay.Numeric.Internal
