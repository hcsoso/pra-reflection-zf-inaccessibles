import TimeTravelZF.StockDeductions
import TimeTravelZF.SourceCoverage

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Stock
open Source.Quote

/-- Arguments may differ between a quoted proof cell and its library entry.
Rebuild only the syntax, without forming a numeral for the whole address. -/
def Same (Δ : List (Formula n)) (a b c d : Term n) (f : Program 2) :=
  Proof Δ (.eq (.binary f a b) (.binary f c d))

section
variable {a b c d : Term n} {f g : Program 2}

def mapClosed (u : Program 1) (h : Same Δ a b c d f) :
    Same Δ a b c d (u.apply₁ f) := by
  let xs : Fin 2 → Term n := Fin.cases a (Fin.cases b Fin.elim0)
  let ys : Fin 2 → Term n := Fin.cases c (Fin.cases d Fin.elim0)
  exact (unaryComp u f xs h).eqTrans (unaryComp u f ys (.refl _)).symmEq

def joinClosed (u : Program 2) (h : Same Δ a b c d f) (i : Same Δ a b c d g) :
    Same Δ a b c d (u.apply₂ f g) := by
  let xs : Fin 2 → Term n := Fin.cases a (Fin.cases b Fin.elim0)
  let ys : Fin 2 → Term n := Fin.cases c (Fin.cases d Fin.elim0)
  exact (binaryComp u f g xs h i).eqTrans (binaryComp u f g ys (.refl _) (.refl _)).symmEq

def litClosed : (i : Nat) → Same Δ a b c d (lit i)
  | 0 => by
    unfold Same lit
    rw [constNat]
    let xs : Fin 2 → Term n := Fin.cases a (Fin.cases b Fin.elim0)
    let ys : Fin 2 → Term n := Fin.cases c (Fin.cases d Fin.elim0)
    let h : Proof Δ (.eq (.app (.zero 2) xs) .zero) := .equation (.zero xs)
    let k : Proof Δ (.eq (.app (.zero 2) ys) .zero) := .equation (.zero ys)
    exact h.eqTrans k.symmEq
  | i+1 => mapClosed .succ (litClosed i)

def tagClosed (i : Nat) (h : Same Δ a b c d f) : Same Δ a b c d (Lowering.fixed i f) :=
  joinClosed .nodeCode (litClosed i) h

def numClosed : (x : Num) → Same Δ a b c d (num x)
  | .var i => tagClosed 0 (litClosed i)
  | .zero => tagClosed 1 (litClosed 0)
  | .succ x => tagClosed 2 (numClosed x)
  | .add x y => tagClosed 3 (joinClosed .pairCode (numClosed x) (numClosed y))
  | .mul x y => tagClosed 4 (joinClosed .pairCode (numClosed x) (numClosed y))

def formClosed : (x : F) → Same Δ a b c d (form x)
  | .eq i j => tagClosed 0 (joinClosed .pairCode (litClosed i) (litClosed j))
  | .mem i j => tagClosed 1 (joinClosed .pairCode (litClosed i) (litClosed j))
  | .prec i j => tagClosed 2 (joinClosed .pairCode (litClosed i) (litClosed j))
  | .roof i => tagClosed 3 (litClosed i)
  | .bank i => tagClosed 4 (litClosed i)
  | .row x i => tagClosed 5 (joinClosed .pairCode (numClosed x) (litClosed i))
  | .numEq x y => tagClosed 6 (joinClosed .pairCode (numClosed x) (numClosed y))
  | .lt x y => tagClosed 7 (joinClosed .pairCode (numClosed x) (numClosed y))
  | .neg x => tagClosed 8 (formClosed x)
  | .conj x y => tagClosed 9 (joinClosed .pairCode (formClosed x) (formClosed y))
  | .ex x => tagClosed 10 (formClosed x)
  | .exN x => tagClosed 11 (formClosed x)

def contextClosed : (g : Ctx) → Same Δ a b c d (contextP g)
  | [] => litClosed 0
  | x :: l => joinClosed .nodeCode (formClosed x) (contextClosed l)

def opClosed (t : Tree) (ht : arithmetic t = true) : Same Δ a b c d (op t) := by
  cases t <;> try contradiction
  case calculate x y _ => exact tagClosed 27 (joinClosed .pairCode (numClosed x) (numClosed y))
  case nonzero x _ => exact tagClosed 28 (numClosed x)
  case rowEq x y i _ =>
    exact tagClosed 29 (joinClosed .pairCode (numClosed x) (joinClosed .pairCode (numClosed y) (litClosed i)))

end
end Stock

end TimeTravelZF.Aux.Replay.Numeric.Internal
