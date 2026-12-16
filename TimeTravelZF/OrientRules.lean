import TimeTravelZF.OrientWalk

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Orient
open Script.Scan Lowering Single ZF.Bisimulation

variable {m : Nat} {xs : Fin m → Term n} {u v p f : Program m}
variable {q : Program 3} {x y a b g d l r : Term n}

open TreeScan.Compare (same)

def equality (hx : Proof Δ (.eq (.app u xs) x)) (hy : Proof Δ (.eq (.app v xs) y)) :
    Proof Δ (.eq (.app ((Source.render templates).apply₁ (fixed 0 (pairCode.apply₂ u v))) xs)
      (same x y)) :=
  unaryComp (Source.render templates) _ xs (fixedEq 0 (binaryComp .pairCode _ _ xs hx hy))

def clashAt (path : Includes clashRule q) (ha : Proof Δ (.eq (.app u xs) a))
    (hg : Proof Δ (.eq (.app v xs) g)) (pos : Proof Δ (present g a))
    (neg : Proof Δ (present g (tagTerm 8 a))) :
    Proof Δ (rawAt q (.app (clashP u v) xs) g) := by
  have z := numeralEquation (Δ := Δ) xs 0
  have e := buildCell 0 (fixedEq 0 ha) hg z z
  exact transport ((mapOne lowerCode e).eqTrans (lowerLeaf _ _)) (.refl _) (clash path pos neg)

def cutAt (path : Includes cutRule q) (ha : Proof Δ (.eq (.app u xs) a))
    (hg : Proof Δ (.eq (.app v xs) g)) (left : Proof Δ (rawAt q (.app p xs) (push a g)))
    (right : Proof Δ (rawAt q (.app f xs) (deniedCtx a g))) :
    Proof Δ (rawAt q (.app (cutP u v p f) xs) g) := by
  have e := buildCell 3 (fixedEq 2 ha) hg (.refl (.app p xs)) (.refl (.app f xs))
  exact transport ((mapOne lowerCode e).eqTrans (lowerCut _ _ _ _)) (.refl _) (cut path left right)

def reflex {us : Fin 2 → Term n} {i c : Program 2} (paths : Diag.Paths q)
    (hi : Proof Δ (.eq (.app i us) x)) (hg : Proof Δ (.eq (.app c us) g))
    (no : Proof Δ (present g (tagTerm 8 (same x x)))) :
    Proof Δ (rawAt q (.app (Source.Clause.reflex i c) us) g) := by
  have book : Proof Δ (.eq (.app (Source.Quote.addr Source.diagonalLeaf.proof [Source.failure]) us)
      (ClosedUse.raw Source.diagonalLeaf)) := by
    have e : us = Fin.cases (us 0) (Fin.cases (us 1) Fin.elim0) := by
      funext j
      refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun z => Fin.elim0 z) k) j <;> rfl
    rw [e]
    exact Stock.addressClosed _ _
  have e := Diag.build hi (Diag.quoteBody us) (equality hi hi) hg book (ClosedUse.rawCtx _)
  exact transport ((mapOne lowerCode e).eqTrans (Diag.lowerTree _ _ _)) (.refl _) (Diag.derive paths no)

end TreeScan.Orient
end TimeTravelZF.Aux.Replay.Numeric.Internal
