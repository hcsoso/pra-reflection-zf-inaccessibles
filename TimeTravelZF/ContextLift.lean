import TimeTravelZF.LiftScope

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan

def mapStep (f : Program 1) : Program 2 :=
  let c : Program 2 := .proj 0
  let first := f.apply₁ (tailP.apply₁ c)
  let later := readTable.apply₃ c (.proj 1) (headP.apply₁ c)
  ifZero.apply₃ c (.zero 2) (nodeCode.apply₂ first later)

def mapNil (f : Program 1) : Proof Δ (.eq (.unary (contextMap f) .zero) .zero) := by
  let xs : Fin 2 → Term n := Fin.cases .zero (Fin.cases (.unary (table (mapStep f)) .zero) Fin.elim0)
  refine (Unary.courseEq (mapStep f) .zero).eqTrans ?_
  unfold mapStep
  exact takeZero (.proj 0) (.zero 2) _ xs (.equation (.proj 0 xs)) (.equation (.zero xs))

def mapCons (f : Program 1) (a g : Term n) :
    Proof Δ (.eq (.unary (contextMap f) (push a g))
      (push (.unary f a) (.unary (contextMap f) g))) := by
  let x := push a g
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases (.unary (table (mapStep f)) x) Fin.elim0)
  have i : Proof Δ (.eq (.app (.proj 0) xs) x) := .equation (.proj 0 xs)
  have first := (unaryComp tailP _ xs i).eqTrans (pairFields.tailNode a g)
  have rest := (unaryComp headP _ xs i).eqTrans (pairFields.headNode a g)
  have later := (ternaryComp .readTable _ (.proj 1) _ xs i (.equation (.proj 1 xs)) rest).eqTrans
    (Unary.readBody (mapStep f) a g)
  refine (Unary.courseEq (mapStep f) x).eqTrans ?_
  unfold mapStep
  exact takeSucc (.proj 0) (.zero 2) _ xs (i.eqTrans (nodeEq _ _))
    (binaryComp .nodeCode _ _ xs (unaryComp f _ xs first) later)

def lifted (g : Term n) := Term.unary (contextMap formulaLift) g

namespace LiftContext

def fail (d g : Term n) :=
  Formula.conj (inScope d g) (.eq (.binary contextScope (lifted g) (.unary .succ d)) .zero)

def move {d g t : Term n} (bad : Proof Δ (fail d g)) (e : Proof Δ (.eq g t)) :
    Proof Δ (fail d t) :=
  .conjIntro (liveEq (mapTwo contextScope e (.refl d)) (.conjLeft bad))
    ((mapTwo contextScope (mapOne (contextMap formulaLift) e.symmEq) (.refl _)).eqTrans
      (.conjRight bad))

def nonempty {d g : Term n} (bad : Proof Δ (fail d g)) : Proof Δ (nonzeroTerm g) := by
  refine .impIntro ?_
  have e : Proof (.eq g .zero :: Δ) (.eq g .zero) := assumeEq
  have atNil := move (PRA.under _ bad) e
  exact .absurd (.impElim (nilScope (.unary .succ d))
    ((mapTwo contextScope (mapNil formulaLift).symmEq (.refl _)).eqTrans (.conjRight atNil)))

def drop {d g t : Term n} (bad : Proof Δ (fail d g)) (e : Proof Δ (.eq t (tl g))) :
    Proof Δ (fail d t) := by
  have cell := (mapTwo .nodeCode (.refl (hd g)) e).eqTrans (PairRange.nonempty (nonempty bad))
  have data := move bad cell.symmEq
  have split := scopeSplit (d := d) (x := hd g) (l := t) (Proof.conjLeft data)
  have head := Lift.formulaScope (a := hd g) (d := d) (Proof.conjLeft split)
  refine .conjIntro (.conjRight split) (.impElim (.peirce (B := .falsum)) (.impIntro ?_))
  have eq := (mapTwo contextScope (mapCons formulaLift (hd g) t).symmEq
    (.refl (.unary .succ d))).eqTrans (Proof.conjRight data)
  exact .absurd (.impElim (scopeCons (PRA.under _ head) (l := lifted t) (.logical (.premise .zero)))
    (PRA.under _ eq))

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
    refine .induction A (.conj (.conj (.imp (.eq _ _) .falsum) (.eq _ _)) (.eq _ _)) ?_ ?_
    · simp only [A,claim,fail,inScope,nonzeroTerm,lifted,after,Internal.lower,Formula.neg,
        Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
        dropRise,Term.subst,Fin.cases_zero]
      exact .conjIntro (move bad (walkZero headP g).symmEq) (startFit g)
    · simp only [A,claim,fail,inScope,nonzeroTerm,lifted,after,Internal.lower,Formula.neg,
        atSuccessor,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
        stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance (rise d) (rise g) (.var 0) (.logical (.premise .zero)))
  simpa only [A,claim,fail,inScope,nonzeroTerm,lifted,after,Internal.lower,Formula.neg,
    Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
    dropRise,Term.subst,Fin.cases_zero] using Proof.allElim g h

end LiftContext

def liftScope {g d : Term n} (ok : Proof Δ (inScope d g)) :
    Proof Δ (inScope (.unary .succ d) (lifted g)) := by
  refine .impIntro ?_
  have h := LiftContext.last d g (.conjIntro (PRA.under _ ok) assumeEq)
  exact .absurd (.impElim (LiftContext.nonempty (Proof.conjLeft h)) (finalZero g (Proof.conjRight h)))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
