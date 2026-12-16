import TimeTravelZF.ClosedUse

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Diag
open Script.Scan Rename Source.Quote

def slots (σ : Nat → Nat) : Rename.Slots n := fun i => Term.numeral (σ i)

theorem shift (σ : Nat → Nat) : slots (n := n) (ZF.up σ) = extend (slots σ) := by
  funext i
  cases i <;> rfl

def quoteRenamed (xs : Fin 2 → Term n) (σ : Nat → Nat) (a : ZF.Formula) :
    Proof Δ (.eq (.app (form (F.embed (a.rename σ))) xs) (shapeTerm 6 (slots σ) a)) := by
  match a with
  | .eq i j =>
    exact fixedEq 0 (binaryComp .pairCode _ _ xs (numeralEquation xs (σ i)) (numeralEquation xs (σ j)))
  | .mem i j =>
    exact fixedEq 1 (binaryComp .pairCode _ _ xs (numeralEquation xs (σ i)) (numeralEquation xs (σ j)))
  | .neg a => exact fixedEq 8 (quoteRenamed xs σ a)
  | .conj a b =>
    exact fixedEq 9 (binaryComp .pairCode _ _ xs (quoteRenamed xs σ a) (quoteRenamed xs σ b))
  | .ex a =>
    rw [shapeTerm,← shift]
    exact fixedEq 10 (quoteRenamed xs (ZF.up σ) a)
termination_by structural a

theorem pairSlots (i j : Nat) : slots (n := n) (ZF.push i (ZF.push j id)) =
    twoSlots (.numeral i) (.numeral j) := by
  funext v
  match v with
  | 0 | 1 | _+2 => rfl

def atom (i : Term n) := rendered (joinCode 0 i i)
def target (i : Term n) := tagTerm 8 (atom i)
def body : Term n := target .zero
def bad : Term n := tagTerm 10 body

def quoteBody (xs : Fin 2 → Term n) :
    Proof Δ (.eq (.app (form (Source.diagonal 0).neg) xs) body) := by
  have e := quoteRenamed (Δ := Δ) xs (ZF.push 0 (ZF.push 0 id)) (template 0)
  rw [pairSlots] at e
  exact fixedEq 8 (e.eqTrans (renderAtom 0 (by decide) .zero .zero).symmEq)

def quoteBad : Proof Δ (.eq (ClosedUse.form Source.failure) bad) :=
  fixedEq 10 (quoteBody (Fin.cases .zero (Fin.cases .zero Fin.elim0)))

def instantiated (i : Term n) :
    Proof Δ (.eq (Inst.result body i) (target i)) := by
  let k := Rename.key (body : Term n) i
  have room := initial (Δ := Δ) (body : Term n) i
  have sub := room.below (bodySmaller (.numeral 8) (atom .zero))
  have h := Target.atRenderedAtom instantiateIndex 0 (by decide) .zero .zero body k sub
  have z := (startAction (Δ := Δ) instantiateIndex body i .zero).eqTrans
    ((Inst.indexEq .zero i).eqTrans (zeroBranch _ _))
  have a := h.eqTrans (mapOne (Source.render ZF.Bisimulation.templates)
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode z z)))
  exact (Commute.launch instantiateIndex body i).eqTrans
    ((Target.atNeg instantiateIndex _ _ _ room.fits).eqTrans (mapTwo .nodeCode (.refl _) a))

end TreeScan.Diag
end TimeTravelZF.Aux.Replay.Numeric.Internal
