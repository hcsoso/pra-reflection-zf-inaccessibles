import TimeTravelZF.BookDispatch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Encode
open Source.Quote
variable {a b c d : Term n} {f h u v : Program 2}
def val (p : Program 2) : Term n := .binary p .zero .zero
abbrev Builds (Δ : List (Formula n)) (p : Program 2) (t : Term n) :=
  Proof Δ (.eq (val p) t)
def args : Fin 2 → Term n := Fin.cases .zero (Fin.cases .zero Fin.elim0)
def ident (p : Program 2) : Builds Δ p (val p) := .refl _
def zero : Builds Δ (lit 0) .zero := numeralEquation args 0
def tag (j : Nat) (e : Builds Δ f a) : Builds Δ (fixed j f) (tagTerm j a) :=
  fixedEq (xs := args) j e
def cons (e : Builds Δ f a) (i : Builds Δ h b) :
    Builds Δ (nodeCode.apply₂ f h) (push a b) :=
  binaryComp .nodeCode _ _ args e i
def join (e : Builds Δ f a) (i : Builds Δ h b) :
    Builds Δ (mk f h) (.binary .pairCode a b) :=
  binaryComp .pairCode _ _ args e i
def cell (j : Nat) (e : Builds Δ f a) (i : Builds Δ h b)
    (left : Builds Δ u c) (right : Builds Δ v d) :
    Builds Δ (cellP j f h u v) (Stock.cellTerm (.numeral j) a b c d) :=
  buildCell (xs := args) j e i left right
def tip (e : Builds Δ f a) (i : Builds Δ h b) :
    Builds Δ (cellP 0 (fixed 0 f) h (lit 0) (lit 0)) (clashCell a b) :=
  cell 0 (tag 0 e) i zero zero
def one (j : Nat) (e : Builds Δ f a) (i : Builds Δ h b) (left : Builds Δ u c) :
    Builds Δ (cellP 1 (fixed j f) h u (lit 0)) (unaryCell j a b c) :=
  cell 1 (tag j e) i left zero
def two (e : Builds Δ f a) (i : Builds Δ h b) (left : Builds Δ u c) (right : Builds Δ v d) :
    Builds Δ (cellP 3 (fixed 2 f) h u v) (cutCell a b c d) :=
  cell 3 (tag 2 e) i left right

def raw (t : Tree) (Γ : Ctx) : Term n := val (addr t Γ)
def Commutes (Δ : List (Formula n)) (t : Tree) (Γ : Ctx) :=
  Proof Δ (.eq (lowered (raw t Γ)) (raw (Replay.lower t Γ) Γ))

def transfer (src : Builds Δ f a) (eq : Proof Δ (.eq (lowered a) b))
    (dst : Builds Δ h b) : Proof Δ (.eq (lowered (val f)) (val h)) :=
  (mapOne lowerCode src).eqTrans (eq.eqTrans dst.symmEq)

def leaf (p g : Program 2) :
    let q := cellP 0 p g (lit 0) (lit 0)
    Proof Δ (.eq (lowered (val q)) (val q)) :=
  transfer (cell 0 (ident p) (ident g) zero zero) (lowerLeaf _ _)
    (cell 0 (ident p) (ident g) zero zero)
end Encode
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
