import TimeTravelZF.RoofInsert

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Birth
open Script.Scan Grid
variable {s N g h x y t a b c d i j r u v : Term n}

structure Growth (p : Program 3) where
  step : ∀ {m} {Γ : List (Formula m)} (N st k : Term m),
    Σ t : Term m, Proof Γ (.eq (.ternary p (.unary .succ k) st N)
      (born N (.ternary p k st N) t))

def growIns : Growth Draw.insertRun := ⟨fun N st k => ⟨baseAt N st k, insNext N st k⟩⟩
def growLoop : Growth Draw.roofRun := ⟨fun N st k => ⟨.zero, loopNext N st k⟩⟩

variable {p : Program 3} {st : Term n}

def Growth.points (G : Growth p) (k : Term n)
    (start : Proof Δ (.eq (.ternary p .zero st N) s)) (h : Proof Δ (slot (dots s) i x)) :
    Proof Δ (slot (dots (.ternary p k st N)) i x) := by
  let a := Term.binary Lists.lookup (dots (.ternary p (.var 0) (rise st) (rise N))) (rise i)
  let b := Term.unary .succ (rise x)
  have e : Proof Δ ((Formula.eq a b).instantiate k) := by
    refine eqInd a b k ?_ ?_
    · simp only [a,b,dots,fst,snd,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_ternary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact (mapTwo Lists.lookup (mapOne .leftCode (mapOne .rightCode start)) (.refl _)).eqTrans h
    · simp only [a,b,dots,fst,snd,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_ternary,Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact (mapTwo Lists.lookup (mapOne .leftCode (mapOne .rightCode
        (G.step (rise N) (rise st) (.var 0)).2)) (.refl _)).eqTrans (oldSlot _ _ assumeEq)
  simpa only [a,b,slot,dots,fst,snd,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_ternary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using e

def Growth.pages (G : Growth p) (k : Term n)
    (start : Proof Δ (.eq (.ternary p .zero st N) s)) (h : Proof Δ (slot (fst s) i x)) :
    Proof Δ (slot (fst (.ternary p k st N)) i x) := by
  let a := Term.binary Lists.lookup (fst (.ternary p (.var 0) (rise st) (rise N))) (rise i)
  let b := Term.unary .succ (rise x)
  have e : Proof Δ ((Formula.eq a b).instantiate k) := by
    refine eqInd a b k ?_ ?_
    · simp only [a,b,fst,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_ternary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact (mapTwo Lists.lookup (mapOne .leftCode start) (.refl _)).eqTrans h
    · simp only [a,b,fst,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_ternary,Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact (mapTwo Lists.lookup ((mapOne .leftCode
        (G.step (rise N) (rise st) (.var 0)).2).eqTrans (archive _ _ _)) (.refl _)).eqTrans
          (keep _ assumeEq)
  simpa only [a,b,slot,fst,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_ternary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using e

def Growth.widthEq (G : Growth p) (k : Term n)
    (start : Proof Δ (.eq (.ternary p .zero st N) s)) :
    Proof Δ (.eq (count (.ternary p k st N)) (.binary .add (count s) k)) := by
  let a := count (.ternary p (.var 0) (rise st) (rise N))
  let b := Term.binary .add (rise (count s)) (.var 0)
  have e : Proof Δ ((Formula.eq a b).instantiate k) := by
    refine eqInd a b k ?_ ?_
    · simp only [a,b,count,size,dots,fst,snd,Formula.instantiate,Formula.subst,
        Term.subst_binary,Term.subst_ternary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact (mapOne Lists.size (mapOne .leftCode (mapOne .rightCode start))).eqTrans
        (addZero _).symmEq
    · simp only [a,b,count,size,dots,fst,snd,atSuccessor,Formula.subst,
        Term.subst_binary,Term.subst_ternary,Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact (mapOne Lists.size (mapOne .leftCode (mapOne .rightCode
        (G.step (rise N) (rise st) (.var 0)).2))).eqTrans
          ((countNext _ _ _).eqTrans ((mapOne .succ assumeEq).eqTrans (addSucc _ _).symmEq))
  simpa only [a,b,count,size,dots,fst,snd,Formula.instantiate,Formula.subst,
    Term.subst_binary,Term.subst_ternary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using e

end TreeScan.Travel.Birth

end TimeTravelZF.Aux.Replay.Numeric.Internal
