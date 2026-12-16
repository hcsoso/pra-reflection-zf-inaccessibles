import TimeTravelZF.ReflexivityRow

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Ax
open Script.Scan Lowering ZF.Bisimulation


def syntaxTerm (a : ZF.Formula) : Term n := Rename.shapeTerm 0 Term.numeral a

def quoteAtom (xs : Fin 2 → Term n) (j : Nat) (lt : j < 2) (i k : Nat) :
    Proof Δ (.eq (.app (Source.Quote.form
      (F.embed (ZF.ObjectTranslation.atom (Rename.template j) i k))) xs)
      (rendered (joinCode j (.numeral i) (.numeral k)))) := by
  have h := Diag.quoteRenamed (Δ := Δ) xs (ZF.push i (ZF.push k id)) (Rename.template j)
  rw [Diag.pairSlots] at h
  exact h.eqTrans (Rename.renderAtom j lt _ _).symmEq

def quote (xs : Fin 2 → Term n) (a : ZF.Formula) :
    Proof Δ (.eq (.app (Source.Quote.form (Source.tr templates a)) xs) (rendered (syntaxTerm a))) := by
  match a with
  | .eq i k => exact quoteAtom xs 0 (by decide) i k
  | .mem i k => exact quoteAtom xs 1 (by decide) i k
  | .neg a => exact (fixedEq 8 (quote xs a)).eqTrans (renderNeg _).symmEq
  | .conj a b =>
    exact (fixedEq 9 (binaryComp .pairCode _ _ xs (quote xs a) (quote xs b))).eqTrans
      (renderJoin _ _).symmEq
  | .ex a =>
    unfold syntaxTerm
    rw [Rename.shapeTerm,Rename.extendNumerals]
    exact (fixedEq 10 (quote xs a)).eqTrans (renderExists _).symmEq
termination_by structural a

def negative (a : ZF.Formula) :
    Proof Δ (.eq (ClosedUse.form (Source.tr templates a).neg) (rendered (negCode (syntaxTerm a)))) :=
  (fixedEq 8 (quote (Fin.cases .zero (Fin.cases .zero Fin.elim0)) a)).eqTrans (renderNeg _).symmEq

def facts (k p d g t : Term n)
    (live : Proof Δ (nonzeroTerm (.binary (checkerBranches 3) (atFrame k p d g) t))) :
    Proof Δ (.conj (nonzeroTerm (.unary axiomCode p)) (present g (negCode (.unary axiomCode p)))) := by
  let xs : Fin 2 → Term n := Fin.cases (atFrame k p d g) (Fin.cases t Fin.elim0)
  have f := unaryComp axiomCode Source.param xs (paramEq (Δ := Δ) k p d g t)
  have c := gammaEq (Δ := Δ) k p d g t
  have tail := unaryComp .succ (.proj 1) xs (Δ := Δ) (.equation (.proj 1 xs))
  have gate := guardValue (binaryComp .contextMember _ _ xs c (fixedEq 2 f)) tail
  have e := ternaryComp .ifZero _ (.zero 2) _ xs f (.equation (.zero xs)) gate
  have v := liveEq e live
  exact .conjIntro (needLive v) (.conjLeft (guardFacts (liveEq (passLive (needLive v)) v)))

end TreeScan.Ax
end TimeTravelZF.Aux.Replay.Numeric.Internal
