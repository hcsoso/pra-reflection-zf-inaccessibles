import TimeTravelZF.TripAgreementWidthMatch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Match.Width
open Script.Scan Lowering Single ZF.Bisimulation
open Commute (delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)


open TreeScan.Travel.Agreement
variable {s t : Program 2} {z : Params (Term n)} {a b l r : Term n}

structure Rules (s t : Program 2) where
  atom : ∀ {n : Nat} {Δ : List (Formula n)} {z : Params (Term n)} {a b : Term n}
    (rel : Source.Clause.Rel), Data Δ s t z (joinCode (Orient.tag rel) a b) →
      Proof Δ (goal s t z (joinCode (Orient.tag rel) a b))
  neg : ∀ {n : Nat} {Δ : List (Formula n)} {z : Params (Term n)} {a : Term n},
    Data Δ s t z (negCode a) → Proof Δ (goal s t z.turn a) → Proof Δ (goal s t z (negCode a))
  join : ∀ {n : Nat} {Δ : List (Formula n)} {z : Params (Term n)} {a b : Term n},
    Data Δ s t z (sourceJoin a b) → Proof Δ (goal s t z a) → Proof Δ (goal s t z b) →
      Proof Δ (goal s t z (sourceJoin a b))
  bind : ∀ {n : Nat} {Δ : List (Formula n)} {z : Params (Term n)} {a : Term n},
    Data Δ s t z (existsCode a) → Proof Δ (goal s t z.down a) → Proof Δ (goal s t z (existsCode a))

def negChild (h : Data Δ s t z (negCode a)) : Data Δ s t z.turn a :=
  ⟨Match.negChild h.toInfo,h.first,h.second⟩

def children (h : Data Δ s t z (sourceJoin a b)) : Data Δ s t z a × Data Δ s t z b :=
  ⟨⟨(Match.children h.toInfo).1,h.first,h.second⟩,
    ⟨(Match.children h.toInfo).2,h.first,h.second⟩⟩

def bindChild (h : Data Δ s t z (existsCode a)) : Data Δ s t z.down a := by
  have e := Match.deeper h.toInfo
  have l := (mapTwo .add (.refl z.x) e).eqTrans (addSucc _ _)
  have r := (mapTwo .add (.refl z.y) e).eqTrans (addSucc _ _)
  exact ⟨Match.bindChild h.toInfo,
    replaceBound (.refl _) (mapOne .succ l.symmEq) (incBound h.first),
    replaceBound (.refl _) (mapOne .succ r.symmEq) (incBound h.second)⟩

def fall {w : Params (Term n)}
    (e : Proof Δ (.eq ((descent s t).child (pack a z)) (pack b w)))
    (lt : Proof Δ (Internal.lower a (.unary .succ b))) (h : Failure Δ s t w b) :
    Proof Δ ((descent s t).Falls (pack a z)) := by
  have size := (mapOne .leftCode e).eqTrans (pairFields.left _ _)
  refine .conjIntro (.impIntro (.impElim (PRA.under _ h.lost) ?_))
    (replaceBound (pairFields.left _ _).symmEq (mapOne .succ size.symmEq) lt)
  exact success (weaken h.info _) ((mapOne (test s t) (PRA.under _ e.symmEq)).eqTrans assumeEq)

def negFall (paths : Rules s t) (h : Failure Δ s t z (negCode a)) :
    Proof Δ ((descent s t).Falls (pack (negCode a) z)) := by
  have f := fields (Δ := Δ) (negCode a) z
  have e : Proof Δ (.eq ((descent s t).child (pack (negCode a) z)) (pack a z.turn)) :=
    takeLt 2 _ (getTag 2 a z) (build (getBody 2 a z) f.2.turn)
  refine fall e (bodySmaller _ _) ⟨negChild h.info,.impIntro ?_⟩
  exact .impElim (PRA.under _ h.lost) (paths.neg (weaken h.info _) assumeEq)

def bindFall (paths : Rules s t) (h : Failure Δ s t z (existsCode a)) :
    Proof Δ ((descent s t).Falls (pack (existsCode a) z)) := by
  have f := fields (Δ := Δ) (existsCode a) z
  have tag := getTag (Δ := Δ) 4 a z
  have e : Proof Δ (.eq ((descent s t).child (pack (existsCode a) z)) (pack a z.down)) :=
    skipLt 3 1 _ tag (skipLt 4 0 _ tag (build (getBody 4 a z) f.2.down))
  refine fall e (bodySmaller _ _) ⟨bindChild h.info,.impIntro ?_⟩
  exact .impElim (PRA.under _ h.lost) (paths.bind (weaken h.info _) assumeEq)

def joinFall (paths : Rules s t) (h : Failure Δ s t z (sourceJoin a b)) :
    Proof Δ ((descent s t).Falls (pack (sourceJoin a b) z)) := by
  let xs := args (sourceJoin a b) z
  have f := (fields (Δ := Δ) (sourceJoin a b) z).2
  have tag := getTag (Δ := Δ) 3 (.binary .pairCode a b) z
  have pair := getBody (Δ := Δ) 3 (.binary .pairCode a b) z
  have l := (unaryComp .leftCode _ xs pair).eqTrans (pairFields.left a b)
  have r := (unaryComp .rightCode _ xs pair).eqTrans (pairFields.right a b)
  have testL := resultEq s t f l
  let P := goal s t z a
  refine Orient.split P ?_ ?_
  · have ok : Proof (P :: Δ) P := assumeEq
    have hit := (PRA.under P testL).eqTrans ok
    have e : Proof (P :: Δ) (.eq ((descent s t).child (pack (sourceJoin a b) z)) (pack b z)) :=
      skipLt 3 0 _ (PRA.under _ tag) (takeLt 3 _ (PRA.under _ tag)
        (Orient.selectYes hit (PRA.under _ (build r f))))
    refine fall e (rightSmaller _ _ _)
      ⟨weaken (children h.info).2 _,.impIntro ?_⟩
    exact .impElim (PRA.under _ (PRA.under P h.lost))
      (paths.join (weaken (weaken h.info P) _) (PRA.under _ ok) assumeEq)
  · have no : Proof (P.neg :: Δ) P.neg := .logical (.premise .zero)
    have miss : Proof (P.neg :: Δ)
        (Formula.eq (.app (resultP s t readP (leftCode.apply₁ body)) xs) .one).neg :=
      .impIntro (.impElim (PRA.under _ no)
        ((PRA.under _ (PRA.under _ testL.symmEq)).eqTrans assumeEq))
    have e : Proof (P.neg :: Δ) (.eq ((descent s t).child (pack (sourceJoin a b) z)) (pack a z)) :=
      skipLt 3 0 _ (PRA.under _ tag) (takeLt 3 _ (PRA.under _ tag)
        (Orient.selectNo miss (PRA.under _ (build l f))))
    exact fall e (leftSmaller _ _ _) ⟨weaken (children h.info).1 _,no⟩

end TreeScan.Match.Width
end TimeTravelZF.Aux.Replay.Numeric.Internal
