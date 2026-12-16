import TimeTravelZF.CommuteDescent

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Commute
open Script.Scan ZF.Bisimulation
open Rename (key Sync agrees depth)

variable {a b r k t w d x y : Term n} {s : Program 2}

namespace Context

def fail (d g : Term n) :=
  Formula.conj (inScope d g)
    (Formula.eq (translated (lifted g)) (imageOf targetLift (translated g))).neg

def move {d g t : Term n} (bad : Proof Δ (fail d g)) (e : Proof Δ (.eq g t)) :
    Proof Δ (fail d t) := by
  have l := mapOne (Source.ctx templates) (mapOne (contextMap formulaLift) e)
  have u := mapOne (imageP targetLift) (mapOne (Source.ctx templates) e.symmEq)
  exact .conjIntro (liveEq (mapTwo contextScope e (.refl d)) (.conjLeft bad))
    (.impIntro (.impElim (PRA.under _ (Proof.conjRight bad))
      ((PRA.under _ l).eqTrans (assumeEq.eqTrans (PRA.under _ u)))))

def empty : Proof Δ (.eq (translated (lifted .zero)) (imageOf targetLift (translated .zero))) := by
  have nil := imageNil (Δ := Δ) (Source.render templates)
  exact ((mapOne (Source.ctx templates) (mapNil formulaLift)).eqTrans nil).eqTrans
    ((mapOne (imageP targetLift) nil).eqTrans (imageNil targetLift)).symmEq

def nonempty {d g : Term n} (bad : Proof Δ (fail d g)) : Proof Δ (nonzeroTerm g) := by
  refine .impIntro ?_
  have e : Proof (.eq g .zero :: Δ) (.eq g .zero) := assumeEq
  exact .impElim (.conjRight (move (PRA.under _ bad) e)) empty

def cons {a g d : Term n} (ok : Proof Δ (fitsAt d a))
    (ih : Proof Δ (.eq (translated (lifted g)) (imageOf targetLift (translated g)))) :
    Proof Δ (.eq (translated (lifted (push a g))) (imageOf targetLift (translated (push a g)))) := by
  have l := (mapOne (Source.ctx templates) (mapCons formulaLift a g (Δ := Δ))).eqTrans
    (imageCons (Source.render templates) _ _)
  have u := (mapOne (imageP targetLift) (imageCons (Source.render templates) a g (Δ := Δ))).eqTrans
    (imageCons targetLift _ _)
  exact l.eqTrans ((mapTwo .nodeCode (liftFormula ok) ih).eqTrans u.symmEq)

def drop {d g t : Term n} (bad : Proof Δ (fail d g)) (e : Proof Δ (.eq t (tl g))) :
    Proof Δ (fail d t) := by
  have cell := (mapTwo .nodeCode (.refl (hd g)) e).eqTrans (PairRange.nonempty (nonempty bad))
  have data := move bad cell.symmEq
  have split := scopeSplit (d := d) (x := hd g) (l := t) (Proof.conjLeft data)
  exact .conjIntro (.conjRight split) (.impIntro (.impElim (PRA.under _ (Proof.conjRight data))
    (cons (a := hd g) (g := t) (d := d) (PRA.under _ (.conjLeft split)) assumeEq)))

def claim (d g i : Term n) :=
  Formula.conj (fail d (after g i)) (Internal.lower (.binary .sub g i) (after g i))

def advance (d g i : Term n) (h : Proof Δ (claim d g i)) :
    Proof Δ (claim d g (.unary .succ i)) := by
  have step := (walkSucc headP i g (Δ := Δ)).eqTrans
    (unaryComp .rightCode .pred (Fin.cases (after g i) Fin.elim0) (.refl _))
  have bad := Proof.conjLeft h
  exact .conjIntro (drop bad step) (nextFit g i (nonempty bad) (.conjRight h))

def last (d g : Term n) (bad : Proof Δ (fail d g)) : Proof Δ (claim d g g) := by
  let A := claim (rise d) (rise g) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.conj (.conj (.imp (.eq _ _) .falsum) (.imp (.eq _ _) .falsum)) (.eq _ _)) ?_ ?_
    · simp only [A,claim,fail,inScope,nonzeroTerm,translated,imageOf,lifted,after,Internal.lower,Formula.neg,
        Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
        dropRise,Term.subst,Fin.cases_zero]
      exact .conjIntro (move bad (walkZero headP g).symmEq) (startFit g)
    · simp only [A,claim,fail,inScope,nonzeroTerm,translated,imageOf,lifted,after,Internal.lower,Formula.neg,
        atSuccessor,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
        stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance (rise d) (rise g) (.var 0) (.logical (.premise .zero)))
  simpa only [A,claim,fail,inScope,nonzeroTerm,translated,imageOf,lifted,after,Internal.lower,Formula.neg,
    Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
    dropRise,Term.subst,Fin.cases_zero] using Proof.allElim g h

end Context

def liftContext {g d : Term n} (ok : Proof Δ (inScope d g)) :
    Proof Δ (.eq (translated (lifted g)) (imageOf targetLift (translated g))) := by
  refine .impElim (.peirce (B := .falsum)) (.impIntro ?_)
  have h := Context.last d g (.conjIntro (PRA.under _ ok) (.logical (.premise .zero)))
  exact .absurd (.impElim (Context.nonempty (Proof.conjLeft h)) (finalZero g (Proof.conjRight h)))

end TreeScan.Commute
end TimeTravelZF.Aux.Replay.Numeric.Internal
