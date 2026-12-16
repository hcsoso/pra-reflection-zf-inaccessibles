import TimeTravelZF.LogicalRows

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan ArityProgram

def existsCode (a : Term n) := tagTerm 4 a
def boundArity (x : Term n) :=
  Term.ternary .ifZero (.binary .sub (.numeral 2) x) (.unary .pred x) x

def existsArity (a : Term n) :
    Proof Δ (.eq (.unary setArity (existsCode a)) (boundArity (.unary setArity a))) := by
  let i := existsCode a
  let xs : Fin 2 → Term n := Fin.cases i (Fin.cases (.unary (table arityStep) i) Fin.elim0)
  have hi : Proof Δ (.eq (.app (.proj 0) xs) i) := .equation (.proj 0 xs)
  have tag := (unaryComp tailP _ xs hi).eqTrans (pairFields.tailNode (.numeral 4) a)
  have body := (unaryComp headP _ xs hi).eqTrans (pairFields.headNode (.numeral 4) a)
  have sub := (ternaryComp .readTable _ (.proj 1) _ xs hi (.equation (.proj 1 xs)) body).eqTrans
    (Unary.readBody arityStep _ _)
  have value := ternaryComp .ifZero _ _ _ xs (binaryComp .sub _ _ xs (numeralEquation xs 2) sub)
    (unaryComp .pred _ xs sub) sub
  have t := (unaryComp .pred _ xs tag).eqTrans (predSucc (.numeral 3))
  have u := (unaryComp .pred _ xs t).eqTrans (predSucc (.numeral 2))
  refine (Unary.courseEq arityStep i).eqTrans ?_
  unfold arityStep
  exact takeSucc (.proj 0) (.zero 2) _ xs (hi.eqTrans (nodeEq _ _))
    (takeSucc _ _ _ xs (i := .numeral 3) tag (takeSucc _ _ _ xs (i := .numeral 2) t
      (chooseTwo xs _ _ _ _ u value)))

def bodyLive {x : Term n} (h : Proof Δ (nonzeroTerm (boundArity x))) :
    Proof Δ (nonzeroTerm x) := by
  refine .impIntro (.impElim (PRA.under _ h) ?_)
  have z : Proof (.eq x .zero :: Δ) (.eq x .zero) := assumeEq
  exact (mapThree .ifZero (.refl _) ((mapOne .pred z).eqTrans predZero) z).eqTrans
    (sameBranches _ _)

def bodyBound {x : Term n} (h : Proof Δ (nonzeroTerm x)) :
    Proof Δ (Internal.lower (.unary .succ (boundArity x)) x) := by
  let t := Term.binary .sub (.numeral 2) x
  refine casesOf (P := .eq t .zero) (Q := .eq t (.unary .succ (.unary .pred t))) (zeroCases t) ?_ ?_
  · have z : Proof (.eq t .zero :: Δ) (.eq t .zero) := assumeEq
    have e := (mapThree .ifZero z (.refl (.unary .pred x)) (.refl x)).eqTrans (zeroBranch _ _)
    exact fitOfGap ((addZero x).eqTrans ((Proof.impElim (zeroCases x) (PRA.under _ h)).eqTrans
      (mapOne .succ e.symmEq)))
  · have s : Proof (.eq t (.unary .succ (.unary .pred t)) :: Δ)
        (.eq t (.unary .succ (.unary .pred t))) := assumeEq
    have e := (mapThree .ifZero s (.refl (.unary .pred x)) (.refl x)).eqTrans (succBranch _ _ _)
    exact fitOfGap ((addSucc x .zero).eqTrans (mapOne .succ ((addZero x).eqTrans e.symmEq)))

def existsScope {d a : Term n}
    (ok : Proof Δ (nonzeroTerm (.binary scopedZF d (existsCode a)))) :
    Proof Δ (nonzeroTerm (.binary scopedZF (.unary .succ d) a)) := by
  let v := Term.unary setArity a
  let t := Term.unary .succ (.unary .succ d)
  have h := liveEq (scopeOpen d _ _ (existsArity a)) ok
  have live := needLive h
  have body := bodyLive live
  have lt := needLive (liveEq (passLive (y := .ternary .ifZero
    (.binary .sub t (boundArity v)) .zero .one) live) h)
  have largerBound := liveEq (subBoth t (boundArity v)).symmEq lt
  exact liveEq (scopeOpen (.unary .succ d) a _ (.refl _)).symmEq
    (scopeMake body (shrinkBound (bodyBound body) largerBound))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
