import TimeTravelZF.ReplaceHit

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Replace
open Script.Scan Lowering ZF.Bisimulation Witness
open Source.Family (atom pairP uniqueP functionalP outputP imageP hitP boundP filterP)
open Source.Schema (selectP relationP prepend)
open Separate (Change lifting opening)
open Transfer (atMap)
local notation "C" => Source.Matrix.cons

variable {a b d k x y : Term n} {xs : Fin 2 → Term n}
variable {s p g u v f h : Program 2} {q : Program 3}
variable {c j l m : Nat} {σ : Nat → Nat}

open ClosedUse (constant constEq)

/-- A fixed quote has a derivation at a specified width. Its wrapper
checks both the exact lowered child and the ordered list of obligations. -/
structure Saved where
  width : Nat
  gamma : Ctx
  tree : Der width 0 gamma
  covered : Stock.SupportedTree tree.erase gamma

namespace Saved

def address (w : Saved) := Source.Quote.addr w.tree.erase w.gamma
def context (w : Saved) := Source.Quote.contextP w.gamma
def cell (w : Saved) (g : Term n) :=
  unaryCell 1 (.binary w.context .zero .zero) g (lowered (.binary w.address .zero .zero))

def gateP (w : Saved) : Program 3 :=
  let t := constant w.context
  let child := lowerCode.apply₁ (constant w.address)
  gate current (cellP 1 (fixed 1 t) TreeScan.contextP child (.zero 3))
    (Keep.checkList w.gamma.length t)

def test (w : Saved) (x g y z : Term n) (eg : Proof Δ (.eq (TreeScan.ctx x) g)) :
    Tests Δ (input x y z) w.gateP (.conj (.eq x (w.cell g))
      (Keep.included g w.gamma.length (.binary w.context .zero .zero))) := by
  let ys := input x y z
  have i := currentEq (Δ := Δ) x y z
  have v := (readCtx i).eqTrans eg
  have t := constEq (Δ := Δ) w.context ys
  have c := unaryComp lowerCode _ ys (constEq (Δ := Δ) w.address ys)
  have zero : Proof Δ (.eq (.app (.zero 3) ys) .zero) := .equation (.zero ys)
  exact guardTest i (buildCell 1 (fixedEq 1 t) v c zero) (Keep.checkEq _ t v)

def elim (w : Saved) (h : Proof Δ (enabled w.gateP q x y)) :
    Proof Δ (.conj (.eq x (w.cell y))
      (Keep.included y w.gamma.length (.binary w.context .zero .zero))) :=
  (w.test x y _ _ (.conjLeft h)).elim (.conjRight h)

def intro (w : Saved) (path : Includes w.gateP q)
    (sub : Proof Δ (Sub (inputs a k) g w.gamma.length w.context)) :
    Proof Δ (Checked q (inputs a k) (Source.weakenP w.address g) g) := by
  let ys := inputs a k
  let goal : Term n := .app g ys
  have child : Proof Δ (.eq (.app w.address ys) (.binary w.address .zero .zero)) :=
    Stock.addressClosed _ _
  have c := (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys (firstEq child))).eqTrans
    (Stock.addressContext w.tree.erase w.gamma .zero .zero)
  have eq := buildCell 1 (fixedEq 1 c) (Proof.refl goal) child (numeralEquation ys 0)
  have sub' : Proof Δ (Keep.included goal w.gamma.length (.binary w.context .zero .zero)) :=
    Keep.move w.gamma.length (Stock.contextClosed w.gamma) sub
  refine transport ((mapOne lowerCode eq).eqTrans (lowerPass 1 (by decide) _ _ _)) (.refl _) ?_
  exact cellIntro path ((w.test (w.cell goal) goal _ _ (cellContext _ _ _ _ _)).intro
    (.conjIntro (.refl _) sub'))

end Saved

def rawBook : Saved := ⟨7, _, Source.Family.rawProof, Stock.rawSupport⟩
def joinBook : Saved := ⟨5, _, Source.Family.joinProof, Stock.joinSupport⟩
def books (extra : Program 3) := eitherP rawBook.gateP (eitherP joinBook.gateP extra)
def full (extra : Program 3) := scan (books extra)

def carry (extra : Program 3) (path : Includes q extra) : Includes q (scan extra) :=
  Clauses.moreRules (Separate.Leaf.carry 10 (.second (.second (.second (.second
    (Separate.Leaf.carry 32 (.second path)))))))

end TreeScan.Replace

end TimeTravelZF.Aux.Replay.Numeric.Internal
