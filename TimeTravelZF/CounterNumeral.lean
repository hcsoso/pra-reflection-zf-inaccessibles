import TimeTravelZF.CounterSuccessor
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Numerals
open Rename
variable {r k i j u v : Term n} {f : Program 2}


def num (i : Term n) := Term.unary numeralZF i
def base : Term n := shapeTerm 0 Term.numeral (ZF.Omega.zero 0)
def rel : Term n := shapeTerm 0 Term.numeral (ZF.Omega.successor 0 1)

def constant : (a : ZF.Formula) →
    Proof Δ (.eq (.app (fixedZF 0 a) Fin.elim0) (shapeTerm 0 Term.numeral a))
  | .eq i j => fixedEq 0 (binaryComp .pairCode _ _ Fin.elim0
      (numeralEquation _ i) (numeralEquation _ j))
  | .mem i j => fixedEq 1 (binaryComp .pairCode _ _ Fin.elim0
      (numeralEquation _ i) (numeralEquation _ j))
  | .neg A => fixedEq 2 (constant A)
  | .conj A B => fixedEq 3 (binaryComp .pairCode _ _ Fin.elim0 (constant A) (constant B))
  | .ex A => by
    rw [shapeTerm,extendNumerals]
    exact fixedEq 4 (constant A)

def nextP := Schema.exP (Schema.conjP (.proj 1) (fixedZF 2 (ZF.Omega.successor 0 1)))

def zeroEq : Proof Δ (.eq (num .zero) base) :=
  Proof.eqTrans (.equation (.recZero (fixedZF 0 (ZF.Omega.zero 0)) nextP Fin.elim0))
    (constant _)

def nextEq (i : Term n) : Proof Δ (.eq (num (.unary .succ i)) (block (num i) rel)) := by
  let xs : Fin 2 → Term n := Fin.cases i (Fin.cases (num i) Fin.elim0)
  exact Proof.eqTrans (.equation (.recSucc (fixedZF 0 (ZF.Omega.zero 0)) nextP Fin.elim0 i))
    (fixedEq 4 (fixedEq 3 (binaryComp .pairCode (.proj 1) _ xs (.equation (.proj 1 xs))
      (Clauses.fixedSyntax xs (ZF.Omega.successor 0 1)))))

def entryEq (f : Program 2) (k : Term n) (e : Proof Δ (.eq x y)) (h : Proof Δ (.eq r t)) :
    Proof Δ (.eq (Rename.entry f x r k) (Rename.entry f y t k)) :=
  mapTwo _ (mapTwo .pairCode e h) (.refl k)

def oneMatch (e : Proof Δ (.eq (act f k r .zero) .zero)) :
    Matches Δ f r k 1 Term.numeral Term.numeral := by
  intro j lt
  match j with
  | 0 => exact e
  | j+1 => exact False.elim (by omega)

def fixBase (room : Room Δ base r k) (e : Proof Δ (.eq (act f k r .zero) .zero)) :
    Proof Δ (.eq (Rename.entry f base r k) base) :=
  (pureAction f).onTemplate (ZF.Omega.zero 0) (ZF.Omega.scoped_zero (by decide : 0 < 1))
    room (oneMatch e)

def downRoom (room : Room Δ (block x y) r k) : Room Δ (sourceJoin x y) (.unary .pred r) k :=
  room.bind (bodySmaller _ _)

def downMatch (room : Room Δ (block x y) r k) (e : Proof Δ (.eq (act f k r .zero) .zero)) :
    Matches Δ f (.unary .pred r) k 2 Term.numeral Term.numeral := by
  have m := (oneMatch e).more (room.deeper (bodySmaller _ _))
  rw [extendNumerals] at m
  exact m

def leftRoom (room : Room Δ (block x y) r k) : Room Δ x (.unary .pred r) k :=
  (downRoom room).below (leftSmaller _ _ _)

def fixBlock (room : Room Δ (block x rel) r k) (e : Proof Δ (.eq (act f k r .zero) .zero))
    (ih : Proof Δ (.eq (Rename.entry f x (.unary .pred r) k) x)) :
    Proof Δ (.eq (Rename.entry f (block x rel) r k) (block x rel)) := by
  have below := downRoom room
  have h := (pureAction f).onTemplate (ZF.Omega.successor 0 1)
    (ZF.Omega.scoped_successor (by decide : 0 < 2) (by decide))
    (below.below (rightSmaller _ _ _)) (downMatch room e)
  exact (atExists f _ _ _ room.fits).eqTrans (mapTwo .nodeCode (.refl _)
    ((atJoin f _ _ _ _ below.fits).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .pairCode ih h))))

end Numerals

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
