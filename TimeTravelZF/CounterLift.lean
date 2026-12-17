import TimeTravelZF.CounterNegative
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Lifted
def imageOfMap (f : Program 1) (g : Term n) := Term.unary (contextMap f) g

def missing (f : Program 1) (g a : Term n) :=
  Formula.conj (present g a) (present (imageOfMap f g) (.unary f a)).neg

def moveMissing (f : Program 1) {g t a : Term n}
    (h : Proof Δ (missing f g a)) (e : Proof Δ (.eq t (tl g))) :
    Proof Δ (missing f t a) := by
  have live := memLive (Proof.conjLeft h)
  have node := PairRange.nonempty live
  have cell := (mapTwo .nodeCode (.refl (hd g)) e).eqTrans node
  have mem := memTransport cell (.refl a) (Proof.conjLeft h)
  have mapped := (mapOne (contextMap f) cell.symmEq).eqTrans (mapCons f (hd g) t)
  refine memberCases (h := hd g) (g := t) mem ?_ ?_
  · refine .impIntro (.absurd (.impElim (PRA.under _ (Proof.conjRight h)) ?_))
    exact memTransport (PRA.under _ mapped) (mapOne f assumeEq.symmEq) (presentHead _ _)
  · refine .impIntro (.conjIntro assumeEq (.impIntro ?_))
    exact .impElim (PRA.under _ (PRA.under _ (Proof.conjRight h)))
      (memTransport (PRA.under _ (PRA.under _ mapped)) (.refl _)
        (presentTail _ assumeEq))

def failure (f : Program 1) (g a i : Term n) :=
  Formula.conj (missing f (after g i) a) (Internal.lower (.binary .sub g i) (after g i))

def failureStart (f : Program 1) (g a : Term n) (h : Proof Δ (missing f g a)) :
    Proof Δ (failure f g a .zero) := by
  have eq := walkZero (Δ := Δ) headP g
  refine .conjIntro (.conjIntro (memTransport eq (.refl _) (.conjLeft h)) (.impIntro ?_))
    (startFit g)
  exact .impElim (PRA.under _ (Proof.conjRight h))
    (memTransport (mapOne (contextMap f) (PRA.under _ eq.symmEq)) (.refl _) assumeEq)

def failureNext (f : Program 1) (g a i : Term n) (h : Proof Δ (failure f g a i)) :
    Proof Δ (failure f g a (.unary .succ i)) := by
  have step := (walkSucc headP i g (Δ := Δ)).eqTrans
    (unaryComp .rightCode .pred (Fin.cases (after g i) Fin.elim0) (.refl _))
  have bad := Proof.conjLeft h
  exact .conjIntro (moveMissing f bad step)
    (nextFit g i (memLive (Proof.conjLeft bad)) (.conjRight h))

/-- A lost member would still be lost after walking the entire input.
The induction formula uses only quantifier-free arithmetic. -/
def failureEnd (f : Program 1) (g a : Term n) (bad : Proof Δ (missing f g a)) :
    Proof Δ (failure f g a g) := by
  let A := failure f (rise g) (rise a) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.conj (.conj (.eq _ _) (.imp (.eq _ _) .falsum)) (.eq _ _)) ?_ ?_
    · simp only [A,failure,missing,present,after,imageOfMap,Internal.lower,Formula.neg,
        Formula.instantiate,Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_one,
        dropRise,Term.subst,Fin.cases_zero]
      exact failureStart f g a bad
    · simp only [A,failure,missing,present,after,imageOfMap,Internal.lower,Formula.neg,
        atSuccessor,Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_one,
        stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (failureNext f (rise g) (rise a) (.var 0) (.logical (.premise .zero)))
  simpa only [A,failure,missing,present,after,imageOfMap,Internal.lower,Formula.neg,
    Formula.instantiate,Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_one,
    dropRise,Term.subst,Fin.cases_zero] using Proof.allElim g h

def mapMember (f : Program 1) {g a : Term n} (mem : Proof Δ (present g a)) :
    Proof Δ (present (imageOfMap f g) (.unary f a)) := by
  refine .impElim (.peirce (B := .falsum)) (.impIntro ?_)
  have bad := failureEnd f g a (.conjIntro (PRA.under _ mem) (.logical (.premise .zero)))
  exact .absurd (.impElim (memLive (Proof.conjLeft (Proof.conjLeft bad)))
    (finalZero g (Proof.conjRight bad)))


end Lifted

variable {b g q r u v : Term n}

def liftPresent (mem : Proof Δ (present g x)) :
    Proof Δ (present (lifted g) (.unary formulaLift x)) :=
  Lifted.mapMember formulaLift mem

def keepInside (a b : Term n) (mem : Proof Δ (present g x))
    (e : Proof Δ (.eq (.unary formulaLift x) y)) :
    Proof Δ (present (inside a b g) y) :=
  presentTail _ (presentTail _ (presentTail _ (memTransport (.refl _) e.symmEq (liftPresent mem))))

def negateFit (ok : Proof Δ (fitsAt d x)) : Proof Δ (fitsAt d (negCode x)) :=
  liveEq (negScope d x).symmEq ok

def moveLength (e : Proof Δ (.eq t u)) (h : Proof Δ (segment q d g b t)) :
    Proof Δ (segment q d g b u) :=
  .conjIntro (replaceBound (.refl _) e (.conjLeft h))
    ((mapTwo (scriptRun rules) e.symmEq (.refl _)).eqTrans (.conjRight h))

def closeLeft (scope : Proof Δ (inScope d g)) (mem : Proof Δ (present g x)) (b : Term n) :
    Proof Δ (segment (push .zero x) d (push (negCode x) g) b .one) :=
  clash d b (.conjLeft (scopePass (memberScope scope mem))) (presentTail _ mem) (presentHead _ _)

/-- The left branch clashes immediately, before control enters the
right branch. No extra continuation is left on the stack. -/
def passCode (x y q : Term n) := splitCode x y (push .zero x) q

def pass (scope : Proof Δ (inScope d g)) (mem : Proof Δ (present g (negCode (sourceJoin x y))))
    (yes : Proof Δ (present g x))
    (sub : Proof Δ (segment q d (push (negCode y) g) b t)) :
    Proof Δ (segment (passCode x y q) d g b (.unary .succ (.unary .succ t))) :=
  moveLength (mapOne .succ ((succAdd .zero t).eqTrans (mapOne .succ (zeroAdd t))))
    (splitNeg scope mem (closeLeft scope yes _) sub)

def passScope (scope : Proof Δ (inScope d g)) (mem : Proof Δ (present g (negCode (sourceJoin x y)))) :
    Proof Δ (inScope d (push (negCode y) g)) :=
  scopeCons (negateFit (.conjRight (joinScope (strip scope mem)))) scope

def forceCode (x q : Term n) := push (.numeral 9) (.binary .pairCode x q)
def conditional (x y : Term n) := negCode (sourceJoin x (negCode y))
def applyCode (x y q : Term n) := passCode x (negCode y) (forceCode y q)
def consequent (y g : Term n) := push y (push (negCode (negCode y)) g)

def applyImp (scope : Proof Δ (inScope d g)) (mem : Proof Δ (present g (conditional x y)))
    (yes : Proof Δ (present g x))
    (sub : Proof Δ (segment q d (consequent y g) b t)) :
    Proof Δ (segment (applyCode x y q) d g b (.unary .succ (.unary .succ (.unary .succ t)))) :=
  pass scope mem yes (double (passScope scope mem) (presentHead _ _) sub)

def consequentScope (scope : Proof Δ (inScope d g)) (mem : Proof Δ (present g (conditional x y))) :
    Proof Δ (inScope d (consequent y g)) :=
  scopeCons (liveEq (negScope d y) (.conjRight (joinScope (strip scope mem)))) (passScope scope mem)

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
