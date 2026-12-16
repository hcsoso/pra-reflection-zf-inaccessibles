import TimeTravelZF.ReplaceSwap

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

open Separate (joined)
open Separate.Leaf (tag)

def payload (a : Term n) := Term.binary .pairCode .zero (Pure.image (skipped a))
def key (t : Term n) :=
  let mem := joinCode 1 .zero (.numeral 2)
  tagTerm 10 (tagTerm 8 (tagTerm 10 (targetJoin mem
    (targetJoin (tagTerm 10 t) (tagTerm 8 (tagTerm 10 (targetJoin mem t)))))))

def keyEq (sc : Proof Δ (fitsAt d a)) :
    Proof Δ (.eq (.unary TriggerKeys.collectKey (payload a))
      (key (rendered (atMap (relationP 1 0 4) a)))) := by
  let ys : Fin 1 → Term n := Fin.cases (payload a) Fin.elim0
  have i : Proof Δ (.eq (.app .leftCode ys) .zero) := pairFields.left _ _
  have r : Proof Δ (.eq (.app .rightCode ys) (Pure.image (skipped a))) := pairFields.right _ _
  have t := (unaryComp (TriggerKeys.matrix TriggerKeys.swapFirst) _ ys r).eqTrans (collectMatrix sc)
  have z := numeralEquation (Δ := Δ) ys 0
  have two := numeralEquation (Δ := Δ) ys 2
  have old := (binaryComp .add _ _ ys i two).eqTrans (zeroAdd _)
  exact fixedEq 10 (fixedEq 8 (fixedEq 10 (joined (tag 1 z old)
    (joined (fixedEq 10 t) (fixedEq 8 (fixedEq 10 (joined (tag 1 z two) t)))))))

def boundEq (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (.eq (.app (boundP 0 1 1).ex.p xs) (key (rendered (atMap (relationP 1 0 4) a)))) := by
  have t := Transfer.pair 1 0 4 sc e
  have mem := rawEq (Δ := Δ) xs 0 2
  exact fixedEq 10 (fixedEq 8 (fixedEq 10 (joined mem
    (joined (fixedEq 10 t) (fixedEq 8 (fixedEq 10 (joined mem t)))))))

def rule := Separate.Leaf.rule 19 [fixed 8 TriggerKeys.collectKey]
def more (extra : Program 3) := eitherP rule extra
def scan (extra : Program 3) := Separate.scanWith (more extra)

def collectionPath (extra : Program 3) : Includes rule (scan extra) :=
  Clauses.moreRules (Separate.Leaf.carry 10 (.second (.second (.second (.second
    (Separate.Leaf.carry 32 (.first .here)))))))

def paths (extra : Program 3) : Compare.BinderPaths (scan extra) :=
  Witness.paths (Separate.extras (more extra))

def retain (extra : Program 3) (m : Nat) (lo : 0 < m := by decide) (hi : m ≤ 32 := by decide) :
    Includes (Keep.rule m) (scan extra) :=
  Separate.retained (more extra) lo hi

def collectLeaf (extra : Program 3) (sc : Proof Δ (fitsAt d a))
    (e : Proof Δ (.eq (.app (.proj 0) xs) a)) (bad : Proof Δ (Has xs g (boundP 0 1 1).ex.neg.p)) :
    Proof Δ (Checked (scan extra) xs
      (Source.Family.collectLeaf (Source.Schema.collectMatrix (.proj 0)) g) g) := by
  have op := fixedEq 19 (binaryComp .pairCode _ _ xs (numeralEquation xs 0)
    (Transfer.translatedSlots (relationP 0 1 3) sc e))
  exact Separate.Leaf.quoted (collectionPath extra) op
    (.conjIntro (Separate.Leaf.negativeKey (keyEq sc) (boundEq sc e) bad) (.refl _))

end TreeScan.Replace

end TimeTravelZF.Aux.Replay.Numeric.Internal
