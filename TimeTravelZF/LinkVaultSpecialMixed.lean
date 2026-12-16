import TimeTravelZF.LinkVaultSpecialBatch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Special
variable {frame deps kind key : Term n}
namespace Mixed
variable {gate : Program 1} {zs shelf : Term n}
/-- The gate sees the entire immutable row, including the original
formula, frame, saved page and ordered dependencies. -/
def inspect (gate : Program 1) : Program 2 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let item : Program 2 := .proj 0
  let id := L (R (R item))
  let last := R (R (R id))
  ifZero.apply₃ (L last)
    (ifZero.apply₃ (L (R last)) (.zero 2) (gate.apply₁ item))
    (Sites.check Library.rule)

def sites (gate : Program 1) (log : Term n) := Entries.allAt (inspect gate) log .zero

def item (k f j v pc l w u ctx xs a refs : Term n) :=
  History.item k f (site j v pc l w) u ctx xs a refs

def guarded (gate : Program 1) (w x : Term n) :=
  Formula.conj (nonzeroTerm (fst w)) (.eq (.unary gate x) .one)

def checkEq (gate : Program 1) (k f j v pc l w u ctx xs a refs : Term n) :
    let x := item k f j v pc l w u ctx xs a refs
    Proof Δ (.eq (.binary (inspect gate) x .zero)
      (.ternary .ifZero l (.ternary .ifZero (fst w) .zero (.unary gate x))
        (.binary (checkAt Library.rule) l (push f ctx)))) := by
  let x := item k f j v pc l w u ctx xs a refs
  let ys : Fin 2 → Term n := Fin.cases x (Fin.cases .zero Fin.elim0)
  have data : Proof Δ (.eq (.app (.proj 0) ys) x) := .equation (.proj 0 ys)
  have y := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  have mid := (unaryComp .rightCode _ ys y).eqTrans (pairFields.right _ _)
  have id := (unaryComp .leftCode _ ys mid).eqTrans (pairFields.left _ _)
  have p1 := (unaryComp .rightCode _ ys id).eqTrans (pairFields.right _ _)
  have p2 := (unaryComp .rightCode _ ys p1).eqTrans (pairFields.right _ _)
  have p3 := (unaryComp .rightCode _ ys p2).eqTrans (pairFields.right _ _)
  have addr := (unaryComp .leftCode _ ys p3).eqTrans (pairFields.left _ _)
  have fr := (unaryComp .rightCode _ ys p3).eqTrans (pairFields.right _ _)
  exact ternaryComp .ifZero _ _ _ ys addr
    (ternaryComp .ifZero _ _ _ ys (unaryComp .leftCode _ ys fr)
      (.equation (.zero ys)) (unaryComp gate _ ys data))
    (Sites.equation Library.rule _ _ _ _ _ _ _ _ _ _ _ _)

def selectLive (a b : Term n) (h : Proof Δ (nonzeroTerm x)) :
    Proof Δ (.eq (.ternary .ifZero x a b) b) :=
  (mapThree .ifZero (Proof.impElim (zeroCases _) h) (.refl _) (.refl _)).eqTrans (succBranch _ _ _)

def selectZero (a b : Term n) (h : Proof Δ (.eq x .zero)) :
    Proof Δ (.eq (.ternary .ifZero x a b) a) :=
  (mapThree .ifZero h (.refl _) (.refl _)).eqTrans (zeroBranch _ _)

def acceptProof (gate : Program 1) (k j v pc w u xs a refs : Term n)
    (ok : Proof Δ (provesAt Library.rule l (push f ctx))) :
    Proof Δ (Entries.valid (inspect gate) .zero (item k f j v pc l w u ctx xs a refs)) :=
  (checkEq _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((selectLive _ _ (checked ok)).eqTrans ok)

def acceptSpecial (ok : Proof Δ (guarded gate w (item k f j v pc .zero w u ctx xs a refs))) :
    Proof Δ (Entries.valid (inspect gate) .zero (item k f j v pc .zero w u ctx xs a refs)) :=
  (checkEq _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((zeroBranch _ _).eqTrans
    ((selectLive _ _ (Proof.conjLeft ok)).eqTrans (Proof.conjRight ok)))
end Mixed
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
