import TimeTravelZF.QuoteAddress

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.ClosedUse
open Lowering Script.Scan
open Source (Closed weakenP useClosed)
open Source

variable {A : F} {p g u l x : Term n} {q : Program 3}

def form (A : F) : Term n := .binary (Quote.form A) .zero .zero
def raw (d : Closed A) : Term n := .binary (Quote.addr d.proof [A]) .zero .zero
def cell (d : Closed A) (g : Term n) :=
  unaryCell 1 (push (form A) .zero) g (lowered (raw d))

def rawCtx (d : Closed A) : Proof Δ (.eq (TreeScan.ctx (raw d)) (push (form A) .zero)) := by
  let xs : Fin 2 → Term n := Fin.cases .zero (Fin.cases .zero Fin.elim0)
  exact (Stock.addressContext d.proof [A] .zero .zero).eqTrans
    (binaryComp .nodeCode (Quote.form A) _ xs (.refl _) (numeralEquation xs 0))

def weakenEq {f v : Program 2} {xs : Fin 2 → Term n} (d : Closed A)
    (child : Proof Δ (.eq (.app f xs) (raw d))) (gamma : Proof Δ (.eq (.app v xs) g)) :
    Proof Δ (.eq (.app (weakenP f v) xs) (unaryCell 1 (push (form A) .zero) g (raw d))) := by
  have c := (unaryComp .rightCode _ xs (unaryComp .rightCode _ xs (firstEq child))).eqTrans
    (rawCtx d)
  exact buildCell 1 (fixedEq 1 c) gamma child (numeralEquation xs 0)

def lowerUse (d : Closed A) (p g : Term n) :
    Proof Δ (.eq (lowered (.binary (useClosed d) p g)) (cell d (translated g))) := by
  let xs : Fin 2 → Term n := Fin.cases p (Fin.cases g Fin.elim0)
  have c : Proof Δ (.eq (.app (Quote.addr d.proof [A]) xs) (raw d)) :=
    Stock.addressClosed _ _
  have v := unaryComp (Δ := Δ) (Source.ctx ZF.Bisimulation.templates) (.proj 1) xs
    (.equation (.proj 1 xs))
  exact (mapOne lowerCode (weakenEq d c v)).eqTrans (lowerPass 1 (by decide) _ _ _)

def constant (f : Program 2) : Program 3 := f.apply₂ (.zero 3) (.zero 3)
def rule (d : Closed A) : Program 3 :=
  let f := constant (Quote.form A)
  let child := lowerCode.apply₁ (constant (Quote.addr d.proof [A]))
  gate current (cellP 1 (fixed 1 (nodeCode.apply₂ f (.zero 3))) TreeScan.contextP child (.zero 3))
    (contextMember.apply₂ TreeScan.contextP f)

def constEq (f : Program 2) (xs : Fin 3 → Term n) :
    Proof Δ (.eq (.app (constant f) xs) (.binary f .zero .zero)) :=
  binaryComp f (.zero 3) (.zero 3) xs (.equation (.zero xs)) (.equation (.zero xs))

def test (d : Closed A) (x g y z : Term n) (eg : Proof Δ (.eq (TreeScan.ctx x) g)) :
    Tests Δ (input x y z) (rule d) (.conj (.eq x (cell d g)) (present g (form A))) := by
  let xs := input x y z
  have i := currentEq (Δ := Δ) x y z
  have v := (readCtx i).eqTrans eg
  have f := constEq (Δ := Δ) (Quote.form A) xs
  have c := unaryComp lowerCode _ xs (constEq (Δ := Δ) (Quote.addr d.proof [A]) xs)
  have zero : Proof Δ (.eq (.app (.zero 3) xs) .zero) := .equation (.zero xs)
  exact guardTest i (buildCell 1 (fixedEq 1 (binaryComp .nodeCode _ _ xs f zero)) v c zero)
    (finalTest (binaryComp .contextMember _ _ xs v f))

def intro (d : Closed A) (path : Includes (rule d) q) (mem : Proof Δ (present g (form A))) :
    Proof Δ (provesAt q (cell d g) g) :=
  cellIntro path ((test d (cell d g) g _ _ (cellContext _ _ _ _ _)).intro (.conjIntro (.refl _) mem))

def elim (d : Closed A) (h : Proof Δ (enabled (rule d) q x g)) :
    Proof Δ (.conj (.eq x (cell d g)) (present g (form A))) :=
  (test d x g _ _ (.conjLeft h)).elim (.conjRight h)

end TreeScan.ClosedUse
end TimeTravelZF.Aux.Replay.Numeric.Internal
