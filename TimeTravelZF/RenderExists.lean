import TimeTravelZF.BinderScope

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan Lowering ZF.Bisimulation

def existsBody (f : Program 2) (a : Term n) :
    let i := existsCode a
    let xs : Fin 2 → Term n := Fin.cases i (Fin.cases (.unary (table f) i) Fin.elim0)
    Proof Δ (.eq (.app (readTable.apply₃ (.proj 0) (.proj 1) (bodyP (.proj 0))) xs)
      (.unary (course f) a)) := by
  intro i xs
  have hi : Proof Δ (.eq (.app (.proj 0) xs) i) := .equation (.proj 0 xs)
  have body := (moreEq hi).eqTrans (tailEq _ _)
  exact (ternaryComp .readTable _ (.proj 1) _ xs hi (.equation (.proj 1 xs)) body).eqTrans
    (Unary.readBody f _ _)

def translateExists (e m : Program 1) (a : Term n) :
    Proof Δ (.eq (.unary (Source.translateWith e m) (existsCode a))
      (existsCode (.unary (Source.translateWith e m) a))) := by
  let i := existsCode a
  let f := translateStep e m
  let xs : Fin 2 → Term n := Fin.cases i (Fin.cases (.unary (table f) i) Fin.elim0)
  have hi : Proof Δ (.eq (.app (.proj 0) xs) i) := .equation (.proj 0 xs)
  have tag := (firstEq hi).eqTrans (headEq (.numeral 4) a)
  refine (Unary.courseEq f i).eqTrans ?_
  unfold f translateStep
  exact skipLt 1 3 _ tag (skipLt 2 2 _ tag (binaryComp .nodeCode _ _ xs tag
    (skipLt 3 1 _ tag (skipLt 4 0 _ tag (existsBody f a)))))

def embedExists (a : Term n) :
    Proof Δ (.eq (.unary TriggerKeys.embedCode (existsCode a))
      (tagTerm 10 (.unary TriggerKeys.embedCode a))) := by
  let i := existsCode a
  let xs : Fin 2 → Term n := Fin.cases i (Fin.cases (.unary (table embedStep) i) Fin.elim0)
  have hi : Proof Δ (.eq (.app (.proj 0) xs) i) := .equation (.proj 0 xs)
  have tag := (firstEq hi).eqTrans (headEq (.numeral 4) a)
  have out := (binaryComp .add _ _ xs tag (numeralEquation xs 6)).eqTrans (numeralSum 4 6)
  refine (Unary.courseEq embedStep i).eqTrans ?_
  unfold embedStep
  exact skipLt 2 2 _ tag (binaryComp .nodeCode _ _ xs out
    (skipLt 3 1 _ tag (skipLt 4 0 _ tag (existsBody embedStep a))))

def renderExists (a : Term n) : Proof Δ (.eq (rendered (existsCode a)) (tagTerm 10 (rendered a))) := by
  have h : Proof Δ (.eq (.unary (Source.translate templates) (existsCode a))
      (existsCode (.unary (Source.translate templates) a))) :=
    translateExists (Source.atomP templates.equality) (Source.atomP templates.membership) a
  exact (renderOpen _).eqTrans ((mapOne TriggerKeys.embedCode h).eqTrans
    ((embedExists _).eqTrans (mapTwo .nodeCode (.refl _) (renderOpen a).symmEq)))

def lowerWitness (a g l : Term n) :
    Proof Δ (.eq (lowered (unaryCell 6 a g l)) (unaryCell 6 a g (lowered l))) := by
  have h := lowerFields (Δ := Δ) .one (tagTerm 6 a) g l .zero
  have tag := (firstEq h.op).eqTrans (headEq (.numeral 6) a)
  have keep := buildCell 1 h.op h.ctx h.left (numeralEquation _ 0)
  exact (lowerOne _ _ _).eqTrans (skipLt 5 1 _ tag (skipLt 6 0 _ tag (takeLt 6 _ tag keep)))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
