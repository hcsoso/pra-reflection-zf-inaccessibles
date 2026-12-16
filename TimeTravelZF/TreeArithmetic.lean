import TimeTravelZF.TreeContext

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Stock Source.Quote

def arithmeticRule (es : List Entry) : Program 3 := (checkedLeaf es).apply₁ (.proj 0)
def rules (es : List Entry) (rest : Program 3) := eitherP (arithmeticRule es) rest

def arithEq (es : List Entry) (x l r : Term n) :
    Proof Δ (.eq (.ternary (arithmeticRule es) x l r) (.unary (checkedLeaf es) x)) := by
  let xs : Fin 3 → Term n := Fin.cases x (Fin.cases l (Fin.cases r Fin.elim0))
  exact unaryComp (checkedLeaf es) (.proj 0) xs (.equation (.proj 0 xs))

def otherRule {es : List Entry} {rest : Program 3} {s u g l r : Term n}
    (ok : Proof Δ (.eq (.ternary rest (cellTerm s u g l r)
      (.unary (scan (rules es rest)) l) (.unary (scan (rules es rest)) r)) .one)) :
    Proof Δ (provesAt (rules es rest) (cellTerm s u g l r) g) :=
  enter ((cell (rules es rest) s u g l r).eqTrans
    ((branchEq _ _ _ _ _).eqTrans (secondChoice _ ok))) (cellContext _ _ _ _ _)

def arithmeticIntro {es : List Entry} (valid : Stock.Valid es) (rest : Program 3)
    (e : Entry) (i : Nat) (pos : es[i]? = some e) (a b : Term n) :
    Proof Δ (provesAt (rules es rest) (.binary (addr e.tree e.ctx) a b) (ctxAt e a b)) := by
  let x := Term.binary (addr e.tree e.ctx) a b
  let f := rules es rest
  have form := leafEq (Δ := Δ) e.tree (valid e (List.mem_of_getElem? pos)).1 e.ctx a b
  have same := (ctxMap form).eqTrans (cellContext _ _ _ _ _)
  have recEq := (mapOne (scan f) form).eqTrans ((leaf f _).eqTrans
    (mapThree f form.symmEq (.refl .zero) (.refl .zero)))
  have first := (arithEq (Δ := Δ) es x .zero .zero).eqTrans (checkedIntro es valid e i pos a b)
  exact enter (recEq.eqTrans ((branchEq _ _ _ _ _).eqTrans (firstChoice _ first))) same

def arithmeticCases {es : List Entry} (valid : Stock.Valid es) {rest : Program 3}
    {x g : Term n} {R : Formula n} (ok : Proof Δ (provesAt (rules es rest) x g))
    (arith : ∀ e ∈ es, e.valid → Proof Δ (.imp
      (.conj (.eq x (.binary (addr e.tree e.ctx) .zero .zero)) (.eq g (ctxAt e .zero .zero))) R))
    (other : Proof Δ (.imp (.conj (.eq (ctx x) g)
      (.eq (branchValue rest (rules es rest) x) .one)) R)) : Proof Δ R := by
  have split := recover ok
  refine branchCases (a := arithmeticRule es) (b := rest) (x := x) (.conjRight split) ?_ ?_
  · let P := Formula.eq (branchValue (arithmeticRule es) (rules es rest) x) .one
    have yes : Proof (P :: Δ) P := .logical (.premise .zero)
    refine .impIntro (checkedElim valid x ((arithEq es x _ _).symmEq.eqTrans yes) ?_)
    intro e mem v
    let E := Formula.eq x (.binary (addr e.tree e.ctx) .zero .zero)
    have eq : Proof (E :: P :: Δ) E := .logical (.premise .zero)
    have form := eq.eqTrans (leafEq e.tree v.1 e.ctx .zero .zero)
    have same := (PRA.under E (PRA.under P (Proof.conjLeft split))).symmEq.eqTrans
      ((ctxMap form).eqTrans (cellContext _ _ _ _ _))
    exact .impIntro (.impElim (PRA.under E (PRA.under P (arith e mem v))) (.conjIntro eq same))
  · exact .impIntro (.impElim (PRA.under _ other)
      (.conjIntro (PRA.under _ (.conjLeft split)) (.logical (.premise .zero))))

def universalLeaf (rest : Program 3) (e : Entry) : Formula 0 :=
  .all (.all (provesAt (rules sourceStock rest)
    (.binary (addr e.tree e.ctx) (.var 1) (.var 0)) (ctxAt e (.var 1) (.var 0))))

theorem leafProofs (rest : Program 3) {t : Tree} {g : Ctx} (cov : SupportedTree t g) :
    ∀ e ∈ Stock.collect t g, Nonempty (Proof [] (universalLeaf rest e)) := by
  intro e he
  obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp (cov e he)
  exact ⟨.allIntro (.allIntro (arithmeticIntro sourceValid rest e i pos (.var 1) (.var 0)))⟩

open Arithmetic.Stopping Source ZF ZF.Bisimulation

theorem sourceLeafProofs (rest : Program 3) {p : Nat}
    (ok : refuteZF.eval (Fin.cases p Fin.elim0) = 1) :
    ∃ u : Tree, u.check 0 0 [] = true ∧ Normal u [] ∧
      (compileWith sourceBuilder).eval (Fin.cases p Fin.elim0) = address u [] ∧
      ∀ e ∈ Stock.collect u [], Nonempty (Proof [] (universalLeaf rest e)) := by
  obtain ⟨t,ht,cov,h⟩ := compile_covered replace_ok Family.separation_ok replacement_ok ok
  exact ⟨Replay.lower t [],lower_checked ht (by simp [Scoped]),lower_normal _ _,
    normalize_correct h,leafProofs rest ((lowerCovered _ _ _).mpr cov)⟩

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
