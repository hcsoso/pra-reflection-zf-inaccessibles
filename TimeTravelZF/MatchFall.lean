import TimeTravelZF.MatchProgram

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Match
open Script.Scan Lowering Single ZF.Bisimulation
open Commute (delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)


variable {s t : Program 2} {q : Program 3} {z : Params (Term n)} {a b l r : Term n}

def getTag (j : Nat) (a : Term n) (z : Params (Term n)) :
    Proof Δ (.eq (.app (tailP.apply₁ src) (args (tagTerm j a) z)) (.numeral j)) :=
  (unaryComp tailP _ _ (fields _ _).1).eqTrans (pairFields.tailNode _ _)

def getBody (j : Nat) (a : Term n) (z : Params (Term n)) :
    Proof Δ (.eq (.app body (args (tagTerm j a) z)) a) :=
  (unaryComp headP _ _ (fields _ _).1).eqTrans (pairFields.headNode _ _)

def fall {w : Params (Term n)}
    (e : Proof Δ (.eq ((descent q s t).child (pack a z)) (pack b w)))
    (lt : Proof Δ (Internal.lower a (.unary .succ b))) (h : Failure Δ q s t w b) :
    Proof Δ ((descent q s t).Falls (pack a z)) := by
  have size := (mapOne .leftCode e).eqTrans (pairFields.left _ _)
  refine .conjIntro (.impIntro (.impElim (PRA.under _ h.lost) ?_))
    (replaceBound (pairFields.left _ _).symmEq (mapOne .succ size.symmEq) lt)
  exact success (weaken h.info _) ((mapOne (test q s t) (PRA.under _ e.symmEq)).eqTrans assumeEq)

def negFall (paths : Compare.Paths q) (h : Failure Δ q s t z (negCode a)) :
    Proof Δ ((descent q s t).Falls (pack (negCode a) z)) := by
  have f := fields (Δ := Δ) (negCode a) z
  have e : Proof Δ (.eq ((descent q s t).child (pack (negCode a) z)) (pack a z.turn)) :=
    takeLt 2 _ (getTag 2 a z) (build (getBody 2 a z) f.2.turn)
  refine fall e (bodySmaller _ _) ⟨negChild h.info,.impIntro ?_⟩
  exact .impElim (PRA.under _ h.lost) (neg paths (weaken h.info _) assumeEq)

def bindFall (paths : Compare.BinderPaths q) (h : Failure Δ q s t z (existsCode a)) :
    Proof Δ ((descent q s t).Falls (pack (existsCode a) z)) := by
  have f := fields (Δ := Δ) (existsCode a) z
  have tag := getTag (Δ := Δ) 4 a z
  have e : Proof Δ (.eq ((descent q s t).child (pack (existsCode a) z)) (pack a z.down)) :=
    skipLt 3 1 _ tag (skipLt 4 0 _ tag (build (getBody 4 a z) f.2.down))
  refine fall e (bodySmaller _ _) ⟨bindChild h.info,.impIntro ?_⟩
  exact .impElim (PRA.under _ h.lost) (bind paths (weaken h.info _) assumeEq)

def joinFall (paths : Compare.Paths q) (h : Failure Δ q s t z (sourceJoin a b)) :
    Proof Δ ((descent q s t).Falls (pack (sourceJoin a b) z)) := by
  let xs := args (sourceJoin a b) z
  have f := (fields (Δ := Δ) (sourceJoin a b) z).2
  have tag := getTag (Δ := Δ) 3 (.binary .pairCode a b) z
  have pair := getBody (Δ := Δ) 3 (.binary .pairCode a b) z
  have l := (unaryComp .leftCode _ xs pair).eqTrans (pairFields.left a b)
  have r := (unaryComp .rightCode _ xs pair).eqTrans (pairFields.right a b)
  have testL := resultEq q s t f l
  let P := goal q s t z a
  refine Orient.split P ?_ ?_
  · have ok : Proof (P :: Δ) P := assumeEq
    have hit := (PRA.under P testL).eqTrans ok
    have e : Proof (P :: Δ) (.eq ((descent q s t).child (pack (sourceJoin a b) z)) (pack b z)) :=
      skipLt 3 0 _ (PRA.under _ tag) (takeLt 3 _ (PRA.under _ tag)
        (Orient.selectYes hit (PRA.under _ (build r f))))
    refine fall e (rightSmaller _ _ _)
      ⟨weaken (children h.info).2 _,.impIntro ?_⟩
    exact .impElim (PRA.under _ (PRA.under P h.lost))
      (join paths (weaken (weaken h.info P) _) (PRA.under _ ok) assumeEq)
  · have no : Proof (P.neg :: Δ) P.neg := .logical (.premise .zero)
    have miss : Proof (P.neg :: Δ)
        (Formula.eq (.app (resultP q s t readP (leftCode.apply₁ body)) xs) .one).neg :=
      .impIntro (.impElim (PRA.under _ no)
        ((PRA.under _ (PRA.under _ testL.symmEq)).eqTrans assumeEq))
    have e : Proof (P.neg :: Δ) (.eq ((descent q s t).child (pack (sourceJoin a b) z)) (pack a z)) :=
      skipLt 3 0 _ (PRA.under _ tag) (takeLt 3 _ (PRA.under _ tag)
        (Orient.selectNo miss (PRA.under _ (build l f))))
    exact fall e (leftSmaller _ _ _) ⟨weaken (children h.info).1 _,no⟩

end TreeScan.Match
end TimeTravelZF.Aux.Replay.Numeric.Internal
