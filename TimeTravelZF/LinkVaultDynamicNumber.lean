import TimeTravelZF.LinkVaultDynamicInduction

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
namespace Dynamic
open Library.Partial.Walk
variable {src : Bool} {R : Formula n}
open Library.Partial
variable {ys zs : Fin 3 → Term n} {P Q : Program 3}
namespace Number
open Library
def claim (f w : Term n) :=
  Formula.eq (.binary Partial.closeCode f (Partial.request 0 w)) (tagTerm 0 (.binary numberValue f w))
def schema : Formula 2 := claim (.var 0) (.var 1)
theorem free : QuantifierFree schema := .eq _ _
theorem inst (f w : Term n) : schema.subst (Fin.cases f (Fin.cases w Fin.elim0)) = claim f w := by
  simp only [schema,claim,Partial.request,tagTerm,Formula.subst,Term.subst_binary,Term.numeral,
    Term.subst_zero,Term.subst,Fin.cases_zero]
  rfl
def test := Test.code schema
def below (w i : Term n) := passes test i w

def earlier (ih : Proof Δ (below w i)) (lt : Proof Δ (Internal.lower i (.unary .succ f))) :
    Proof Δ (claim f w) := by
  rw [← inst]
  exact (Test.correct _ free).take (Inputs.read ih lt)

def slot (i w : Term n) :
    Proof Δ (.eq (.binary protectSlot i (Partial.request 0 w)) (tagTerm 0 (Env.get w i))) := by
  let ts : Fin 2 → Term n := Fin.cases i (Fin.cases (Partial.request 0 w) Fin.elim0)
  have a : Proof Δ (.eq (.app (.proj 0) ts) i) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (Partial.request 0 w)) := .equation (.proj 1 ts)
  have l := (unaryComp .leftCode _ ts b).eqTrans (pairFields.left _ _)
  have r := (unaryComp .rightCode _ ts b).eqTrans (pairFields.right _ _)
  have diff := (binaryComp .sub _ _ ts l a).eqTrans (zeroSub _)
  have indexEq := (binaryComp .sub _ _ ts a l).eqTrans (subZero _)
  exact takeZero _ _ _ ts diff (fixedEq 0 (binaryComp getDefault _ _ ts r indexEq))

abbrev Rel (Δ : List (Formula n)) (ys zs : Fin 3 → Term n) (P Q : Program 3) :=
  Proof Δ (.eq (.app P ys) (tagTerm 0 (.app Q zs)))

def via {p b : Program 3} (l : Proof Δ (.eq (.app p ys) (tagTerm 0 x)))
    (r : Proof Δ (.eq (.app b zs) x)) : Rel Δ ys zs p b :=
  l.eqTrans (mapTwo .nodeCode (.refl _) r.symmEq)

def branch {A B U V : Program 3} (k : Nat) (eq : Across Δ ys zs P)
    (yes : Rel Δ ys zs A B) (no : Rel Δ ys zs U V) :
    Rel Δ ys zs (ifLt P (constNat 3 k) A U) (ifLt P (constNat 3 k) B V) := by
  let d := Program.sub.apply₂ (constNat 3 k) P
  let t := Term.app d zs
  have same := two .sub ((numeralEquation (Δ := Δ) ys k).eqTrans (numeralEquation zs k).symmEq) eq
  refine casesOf (P := .eq t .zero) (Q := .eq t (.unary .succ (.unary .pred t))) (zeroCases t) ?_ ?_
  · exact via (takeZero d U A ys ((PRA.under _ same).eqTrans assumeEq) (PRA.under _ no))
      (takeZero d V B zs assumeEq (.refl _))
  · exact via (takeSucc d U A ys (i := .unary .pred t) ((PRA.under _ same).eqTrans assumeEq)
      (PRA.under _ yes)) (takeSucc d V B zs assumeEq (.refl _))

def low (f w : Term n) :
    Rel Δ (Partial.inputs protectSlot zeroSlot f (Partial.request 0 w)) (Eval.inputs f w)
      (protectSlot.apply₂ (bodyP (.proj 0)) (.proj 2))
      (getDefault.apply₂ (.proj 2) (bodyP (.proj 0))) := by
  let y := Partial.inputs protectSlot zeroSlot f (Partial.request 0 w)
  let z := Eval.inputs f w
  have a := moreEq (Partial.first (Δ := Δ) protectSlot zeroSlot f (Partial.request 0 w))
  have b := moreEq (Eval.first (Δ := Δ) f w)
  exact via ((binaryComp protectSlot _ (.proj 2) y a (.equation (.proj 2 y))).eqTrans (slot _ _))
    (binaryComp getDefault (.proj 2) _ z (.equation (.proj 2 z)) b)
end Number
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
