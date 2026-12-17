import TimeTravelZF.CounterWitness
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Numerals
open Rename
variable {r k i j u v : Term n} {f : Program 2}

variable {g b w : Term n}

def stepFormula : ZF.Formula :=
  ZF.Formula.imp (.mem 0 1) (.ex (.conj (.mem 0 2) (ZF.Omega.successor 1 0)))

def law (w : Term n) := shapeTerm 0 (slots w) (ZF.Formula.all stepFormula)
def ruleBody (w : Term n) := shapeTerm 0 (extend (slots w)) stepFormula

theorem stepScoped : stepFormula.Scoped 2 := by
  simp only [stepFormula, ZF.Formula.imp, ZF.Formula.scoped_neg, ZF.Formula.scoped_conj,
    ZF.Formula.scoped_mem, ZF.Formula.scoped_ex]
  exact ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,
    ZF.Omega.scoped_successor (by decide) (by decide)⟩

theorem lawScoped : (ZF.Formula.all stepFormula).Scoped 1 := by
  simpa only [ZF.Formula.all,ZF.Formula.scoped_neg,ZF.Formula.scoped_ex] using stepScoped

def liftLaw (w : Term n) :
    Proof Δ (.eq (.unary formulaLift (law w)) (law (.unary .succ w))) := by
  have m : Matches Δ liftIndex (law w) (Rename.key (law w) .zero) 1
      (slots w) (slots (.unary .succ w)) := fun _ _ => liftAt _ _
  exact (liftStart _).eqTrans ((pureAction liftIndex).onTemplate _ lawScoped (initial _ _) m)

def data (i w : Term n) : Successor.Data n where
  oldMem := memAt w
  oldNum := num i
  stepBody := ruleBody (.unary .succ w)
  newMem := memAt (.unary .succ w)
  succRel := reversedRel
  deniedBody := body (.unary .succ i) (.unary .succ (.unary .succ w))
  numBody := successorBody i

private theorem relShape (w : Term n) :
    shapeTerm 0 (extend (ZF.push .zero (slots (.unary .succ w)))) (ZF.Omega.successor 1 0) =
      reversedRel := by
  simp only [reversedRel,ZF.Omega.successor,ZF.Formula.all,ZF.Formula.iff,ZF.Formula.imp,
    ZF.Formula.disj,shapeTerm,extend,twoSlots,ZF.push,Term.one,Term.unary]

def stepInstance (i w : Term n) :
    Proof Δ (.eq (.binary formulaInstantiate (negCode (data i w).stepBody) .zero)
      (negCode (data i w).implication)) := by
  have h := Clauses.substitute (Δ := Δ) (.neg stepFormula)
    ((ZF.Formula.scoped_neg _ _).mpr stepScoped) (slots (.unary .succ w)) .zero
  have e : shapeTerm 0 (ZF.push (.zero : Term n) (slots (.unary .succ w))) stepFormula =
      (data i w).implication := by
    simp only [stepFormula,ZF.Formula.imp,shapeTerm,relShape]
    rfl
  rw [shapeTerm,shapeTerm,e] at h
  exact h

def equations (i w : Term n) : (data i w).Equations Δ where
  step := stepInstance _ _
  member := useMember i (.unary .succ w)
  numeral := useNum i

/-- One local implication in the induction on numeral existence.
The tail may be any script continuation. -/
def successorRun (b : Term n) (scope : Proof Δ (inScope d g))
    (old : Proof Δ (present g (existsNum i w)))
    (step : Proof Δ (present g (law w)))
    (no : Proof Δ (present g (negCode (existsNum (.unary .succ i) w)))) :
    Proof Δ (segment (data i w).code d g b (.numeral 16)) := by
  have e := (mapOne formulaLift (liftDenial (Δ := Δ) (.unary .succ i) w)).eqTrans
    (liftDenial _ _)
  exact (data i w).run (equations _ _) b scope old step (liftLaw w) no e

end Numerals

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
