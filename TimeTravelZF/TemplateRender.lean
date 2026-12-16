import TimeTravelZF.TemplateAction

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Rename
open Lowering Script.Scan

def embedAtom (j : Nat) (lt : j < 2) (x y : Term n) :
    Proof Δ (.eq (.unary TriggerKeys.embedCode (joinCode j x y)) (joinCode j x y)) := by
  let i := joinCode j x y
  let xs : Fin 2 → Term n := Fin.cases i (Fin.cases (.unary (table embedStep) i) Fin.elim0)
  have hi : Proof Δ (.eq (.app (.proj 0) xs) i) := .equation (.proj 0 xs)
  have tag := (firstEq hi).eqTrans (headEq (.numeral j) (.binary .pairCode x y))
  refine (Unary.courseEq embedStep i).eqTrans ?_
  unfold embedStep
  exact chooseAtom j lt _ tag hi

def embedTemplate (v : Slots n) (a : ZF.Formula) :
    Proof Δ (.eq (.unary TriggerKeys.embedCode (shapeTerm 0 v a)) (shapeTerm 6 v a)) := by
  match a with
  | .eq i j => exact embedAtom 0 (by decide) (v i) (v j)
  | .mem i j => exact embedAtom 1 (by decide) (v i) (v j)
  | .neg a =>
    exact (embedNeg (shapeTerm 0 v a)).eqTrans
      (mapTwo .nodeCode (.refl _) (embedTemplate v a))
  | .conj a b =>
    exact (embedJoin (shapeTerm 0 v a) (shapeTerm 0 v b)).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (embedTemplate v a) (embedTemplate v b)))
  | .ex a =>
    exact (embedExists (shapeTerm 0 (extend v) a)).eqTrans
      (mapTwo .nodeCode (.refl _) (embedTemplate (extend v) a))
termination_by structural a

def translateAtom (e m : Program 1) (j : Nat) (lt : j < 2) (x y : Term n) :
    Proof Δ (.eq (.unary (Source.translateWith e m) (joinCode j x y))
      (.unary (if j = 0 then e else m) (key x y))) := by
  let i := joinCode j x y
  let f := translateStep e m
  let xs : Fin 2 → Term n := Fin.cases i (Fin.cases (.unary (table f) i) Fin.elim0)
  have hi : Proof Δ (.eq (.app (.proj 0) xs) i) := .equation (.proj 0 xs)
  have tag := (firstEq hi).eqTrans (headEq (.numeral j) (key x y))
  have p := (moreEq hi).eqTrans (tailEq (.numeral j) (key x y))
  refine (Unary.courseEq f i).eqTrans ?_
  unfold f translateStep
  match j with
  | 0 => exact takeLt 0 _ tag (unaryComp e _ _ p)
  | 1 => exact skipLt 1 0 _ tag (takeLt 1 _ tag (unaryComp m _ _ p))
  | j+2 => exact False.elim (by omega)

open ZF.Bisimulation

def template (j : Nat) := if j = 0 then templates.equality else templates.membership

theorem scopedTemplate (j : Nat) : (template j).Scoped 2 := by
  unfold template
  split
  · exact same_scoped
  · exact belongs_scoped

def renderAtom (j : Nat) (lt : j < 2) (x y : Term n) :
    Proof Δ (.eq (rendered (joinCode j x y)) (shapeTerm 6 (twoSlots x y) (template j))) := by
  have h : Proof Δ (.eq (.unary (Source.translate templates) (joinCode j x y))
      (.unary (Source.atomP (template j)) (key x y))) := by
    unfold template
    rw [apply_ite Source.atomP]
    exact translateAtom (Source.atomP templates.equality) (Source.atomP templates.membership) j lt x y
  exact (renderOpen _).eqTrans ((mapOne TriggerKeys.embedCode
    (h.eqTrans (substituteTemplate _ (scopedTemplate j) x y))).eqTrans
    (embedTemplate _ _))

def Action.renderAtomEq {s : Program 2} (f : Action s 6)
    (j : Nat) (lt : j < 2) (x y r k : Term n)
    (room : Room Δ (rendered (joinCode j x y)) r k) :
    Proof Δ (.eq (.binary f.run (key (rendered (joinCode j x y)) r) k)
      (rendered (joinCode j (act s k r x) (act s k r y)))) := by
  have h := renderAtom (Δ := Δ) j lt x y
  exact (mapTwo f.run (mapTwo .pairCode h (.refl r)) (.refl k)).eqTrans
    ((f.onTemplate _ (scopedTemplate j) (room.change h) (pairAction s r k x y)).eqTrans
      (renderAtom j lt _ _).symmEq)

end TreeScan.Rename
end TimeTravelZF.Aux.Replay.Numeric.Internal
