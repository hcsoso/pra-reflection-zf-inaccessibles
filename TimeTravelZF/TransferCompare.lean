import TimeTravelZF.TransferBounds

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Transfer
open Script.Scan Lowering Single ZF.Bisimulation
open Source.Schema (prepend offset selectP relationP atSlots compareWith)
open Raise (Bound plus)

variable {s t p c : Program 2} {extra : Program 3} {m i j : Nat}
variable {xs : Fin 2 → Term n} {x y a b g d : Term n}

def compare (extra : Program 3) (h : Align.Tail s t)
    (head : Proof Δ (Align.head s t .one .zero .zero .zero))
    (hs : Bound s m) (ht : Bound t m) (sc : Proof Δ (fitsAt d a))
    (e : Proof Δ (.eq (.app p xs) a)) (ctx : Proof Δ (.eq (.app c xs) g))
    (eq : Proof Δ (present g (Compare.same .one .zero)))
    (pos : Proof Δ (present g (rendered (atMap s a))))
    (neg : Proof Δ (present g (tagTerm 8 (rendered (atMap t a))))) :
    Proof Δ (rawAt (Clauses.checker extra)
      (.app (compareWith Source.Matrix.matrixP (atSlots s p) (atSlots t p) c 1 0) xs) g) := by
  have ok := Match.compare (Match.rules extra h) head sc (Raise.scope hs .zero sc) (Raise.scope ht .zero sc)
  exact Compare.importMatrix (Compare.paths (Clauses.books extra)).keep
    (slotsEq s e) (slotsEq t e) (coords xs) ctx (Compare.includeThree eq pos neg) ok

def selection (extra : Program 3) (order : (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1))
    (sc : Proof Δ (fitsAt d a))
    (e : Proof Δ (.eq (.app p xs) a)) (ctx : Proof Δ (.eq (.app c xs) g))
    (eq : Proof Δ (present g (Compare.same .one .zero)))
    (pos : Proof Δ (present g (rendered (atMap (selectP i 4) a))))
    (neg : Proof Δ (present g (tagTerm 8 (rendered (atMap (selectP j 4) a))))) :
    Proof Δ (rawAt (Clauses.checker extra) (.app (Source.Schema.transfer i j 4 p c) xs) g) :=
  compare extra (Align.selectTail i j 4) (Align.prependHead (offset 4) i j order _ _)
    (selectBound (by omega)) (selectBound (by omega)) sc e ctx eq pos neg

def relation (extra : Program 3) (sc : Proof Δ (fitsAt d a))
    (e : Proof Δ (.eq (.app p xs) a)) (ctx : Proof Δ (.eq (.app c xs) g))
    (eq : Proof Δ (present g (Compare.same .one .zero)))
    (pos : Proof Δ (present g (rendered (atMap (relationP 1 2 6) a))))
    (neg : Proof Δ (present g (tagTerm 8 (rendered (atMap (relationP 0 2 6) a))))) :
    Proof Δ (rawAt (Clauses.checker extra)
      (.app (compareWith Source.Matrix.matrixP (atSlots (relationP 1 2 6) p)
        (atSlots (relationP 0 2 6) p) c 1 0) xs) g) :=
  compare extra (Align.relationTail 1 0 2 6)
    (Align.prependHead (selectP 2 6) 1 0 (.inl ⟨rfl,rfl⟩) _ _)
    (relationBound (by decide) (by decide)) (relationBound (by decide) (by decide)) sc e ctx eq pos neg

end TreeScan.Transfer
end TimeTravelZF.Aux.Replay.Numeric.Internal
