import TimeTravelZF.QuoteDiagonal

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Diag
open Script.Scan Lowering ZF.Bisimulation

def last (i g : Term n) :=
  clashCell (target i) (deniedCtx (target i) (deniedCtx bad g))

def right (i g : Term n) :=
  unaryCell 7 (Inst.keyTerm body i) (deniedCtx bad g) (last i g)

def left (g c : Term n) := unaryCell 1 (push (ClosedUse.form Source.failure) .zero) (push bad g) c

def tree (i g c : Term n) := cutCell bad g (left g c) (right i g)

def rebuilt (i g c : Term n) := cutCell bad g (left g (lowered c))
  (Inst.expanded (Inst.keyTerm body i) (deniedCtx bad g) (last i g) (target i))

def build {p a d v f : Program 2} {xs : Fin 2 → Term n} {i g c : Term n}
    (index : Proof Δ (.eq (.app p xs) i)) (diag : Proof Δ (.eq (.app a xs) body))
    (actual : Proof Δ (.eq (.app d xs) (atom i))) (gamma : Proof Δ (.eq (.app v xs) g))
    (child : Proof Δ (.eq (.app f xs) c))
    (ctxEq : Proof Δ (.eq (ctx c) (push (ClosedUse.form Source.failure) .zero))) :
    Proof Δ (.eq (.app (Source.reflWith p a d v f) xs) (tree i g c)) := by
  have z := numeralEquation (Δ := Δ) xs 0
  have u := (unaryComp .rightCode _ xs (unaryComp .rightCode _ xs (firstEq child))).eqTrans ctxEq
  have b := fixedEq 10 diag
  have l := buildCell 1 (fixedEq 1 u) (binaryComp .nodeCode _ _ xs b gamma) child z
  have next := binaryComp .nodeCode _ _ xs (fixedEq 8 b) gamma
  have t := fixedEq 8 actual
  have leaf := buildCell 0 (fixedEq 0 t) (binaryComp .nodeCode _ _ xs (fixedEq 8 t) next) z z
  have r := buildCell 1 (fixedEq 7 (binaryComp .pairCode _ _ xs diag index)) next leaf z
  exact buildCell 3 (fixedEq 2 b) gamma l r

def reflexivityEq (i g : Term n) :
    Proof Δ (.eq (.binary Source.reflexivity i g)
      (tree i (translated g) (ClosedUse.raw Source.diagonalLeaf))) := by
  let xs : Fin 2 → Term n := Fin.cases i (Fin.cases g Fin.elim0)
  have u : Proof Δ (.eq (.app (.proj 0) xs) i) := .equation (.proj 0 xs)
  have v := unaryComp (Δ := Δ) (Source.ctx templates) (.proj 1) xs (.equation (.proj 1 xs))
  have h := unaryComp (Source.render templates) _ xs (fixedEq 0 (binaryComp .pairCode _ _ xs u u))
  have c : Proof Δ (.eq (.app (Source.Quote.addr Source.diagonalLeaf.proof [Source.failure]) xs)
      (ClosedUse.raw Source.diagonalLeaf)) := Stock.addressClosed _ _
  exact build u (quoteBody xs) h v c (ClosedUse.rawCtx _)

def lowerTree (i g c : Term n) :
    Proof Δ (.eq (lowered (tree i g c)) (rebuilt i g c)) := by
  have l := lowerPass (Δ := Δ) 1 (by decide) (push (ClosedUse.form Source.failure) .zero)
    (push bad g) c
  have e : Proof Δ (.eq (lowered (last i g)) (last i g)) := lowerLeaf _ _
  have h : Proof Δ (.eq (ctx (lowered (last i g))) (deniedCtx (target i) (deniedCtx bad g))) :=
    (ctxMap e).eqTrans (cellContext _ _ _ _ _)
  have r := Inst.lowerInstance (p := Inst.keyTerm body i) (l := last i g) h
  have u := r.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (.refl _) e))
  exact (lowerCut bad g (left g c) (right i g)).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode l u))

end TreeScan.Diag
end TimeTravelZF.Aux.Replay.Numeric.Internal
