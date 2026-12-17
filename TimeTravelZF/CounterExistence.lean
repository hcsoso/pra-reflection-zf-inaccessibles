import TimeTravelZF.CounterInductive
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Numerals
open Rename
variable {r k i j u v : Term n} {f : Program 2}

variable {g b w q : Term n}

def scopeMore (h : Proof Δ (fitsAt d x)) :
    Proof Δ (fitsAt (.unary .succ d) x) := by
  have h' := toValue h
  exact liveEq (scopeOpen _ _ _ (.refl _)).symmEq
    (scopedBy (needLive h') (withinNext (slotBound h')))

def zeroFits : Proof Δ (fitsAt .one (num .zero)) := by
  have h : Clauses.Covers Δ .one 1 Term.numeral := by
    intro i hi
    match i with
    | 0 => exact withinSelf _
    | i+1 => exact False.elim (by omega)
  exact liveEq (mapTwo scopedZF (.refl _) zeroEq.symmEq)
    (Clauses.scope (ZF.Omega.zero 0) (ZF.Omega.scoped_zero (by decide : 0 < 1)) h)

def relFits : Proof Δ (fitsAt (.unary .succ .one) rel) := by
  have h : Clauses.Covers Δ (.unary .succ .one) 2 Term.numeral := by
    intro i hi
    match i with
    | 0 => exact firstSlot _
    | 1 => exact withinSelf _
    | i+2 => exact False.elim (by omega)
  exact Clauses.scope (ZF.Omega.successor 0 1)
    (ZF.Omega.scoped_successor (by decide : 0 < 2) (by decide)) h

def nextFits (h : Proof Δ (fitsAt .one (num i))) :
    Proof Δ (fitsAt .one (num (.unary .succ i))) :=
  liveEq (mapTwo scopedZF (.refl _) (nextEq _).symmEq)
    (formExists (formJoin (scopeMore h) relFits))

def numFits (i : Term n) : Proof Δ (fitsAt .one (num i)) := by
  let A := fitsAt .one (num (.var 0 : Term (n+1)))
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) .falsum) ?_ ?_
    · simp only [A,fitsAt,num,nonzeroTerm,Formula.neg,Formula.instantiate,Formula.subst,
        Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst,Fin.cases_zero]
      exact zeroFits
    · simp only [A,fitsAt,num,nonzeroTerm,Formula.neg,atSuccessor,Formula.subst,
        Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst,Fin.cases_zero]
      exact .impIntro (nextFits (.logical (.premise .zero)))
  simpa only [A,fitsAt,num,nonzeroTerm,Formula.neg,Formula.instantiate,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst,Fin.cases_zero]
    using Proof.allElim i h

def existsFits (i : Term n) (h : Proof Δ (fitsAt (.unary .succ d) (memAt w))) :
    Proof Δ (fitsAt d (existsNum i w)) := by
  have v := toValue (numFits (Δ := Δ) i)
  have fit := scopedBy (needLive v) (extendBound (incBound (firstSlot d)) (slotBound v))
  exact formExists (formJoin h (liveEq (scopeOpen _ _ _ (.refl _)).symmEq fit))

def start (w : Term n) := block (memAt w) base
def seed (w : Term n) := push .zero (existsNum .zero w)
def grow (i w q : Term n) := Counter.join (existsNum i w) (data i w).code q
def longer (t : Term n) := Term.unary .succ (.binary .add (.numeral 16) t)

def startEq (w : Term n) : Proof Δ (.eq (existsNum .zero w) (start w)) :=
  mapTwo .nodeCode (.refl _) (joinEq (.refl _) zeroEq)

def initialRun (b : Term n) (scope : Proof Δ (inScope d g)) (yes : Proof Δ (present g (start w)))
    (no : Proof Δ (present g (negCode (existsNum .zero w)))) :
    Proof Δ (segment (seed w) d g b .one) := by
  have mem := memTransport (.refl _) (startEq w) yes
  exact clash _ _ (.conjLeft (scopePass (memberScope scope mem))) mem no

def available (i : Term n) (scope : Proof Δ (inScope d g)) (yes : Proof Δ (present g (start w))) :
    Proof Δ (fitsAt d (existsNum i w)) :=
  existsFits i (.conjLeft (joinScope (existsScope (memberScope scope yes))))

/-- Each extra digit of the unary numeral costs a cut and sixteen
local instructions. The recursive premise keeps the same d and b. -/
def growRun (scope : Proof Δ (inScope d g)) (yes : Proof Δ (present g (start w)))
    (step : Proof Δ (present g (law w)))
    (no : Proof Δ (present g (negCode (existsNum (.unary .succ i) w))))
    (sub : Proof Δ (segment q d (push (negCode (existsNum i w)) g) b t)) :
    Proof Δ (segment (grow i w q) d g b (longer t)) := by
  have fit := available i scope yes
  exact cut fit (successorRun _ (scopeCons fit scope) (presentHead _ _)
    (presentTail _ step) (presentTail _ no)) sub

end Numerals

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
