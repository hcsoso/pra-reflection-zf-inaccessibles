import TimeTravelZF.LinkVaultDynamicJoin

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
namespace Project
variable {op : Program 2}
/-- One induction index contains the three table addresses. The numerical
walk on the output can need a larger initial allowance than on the input. -/
def index (f r h s g t : Term n) := pair (pair f r) (addr h s g t)
def env (k u v : Term n) := pair k (pair u v)
def conditions (op : Program 2) (f r s g t k u v : Term n) :=
  Formula.conj (.eq (Rename.Target.entry op f r k) g)
    (.conj (Internal.lower r f)
    (.conj (Internal.lower s f) (.conj (Internal.lower (fst u) s)
    (.conj (Internal.lower t g) (.conj (Internal.lower (fst v) t)
    (.conj (.eq (Rename.depth u s) (Rename.depth v t)) (.eq (snd u) (snd v))))))))
def same (f s g t u v : Term n) := Formula.eq (Walk.entry true f s u) (Walk.entry true g t v)
def claim (op : Program 2) (f r h s g t k u v : Term n) :=
  Formula.imp (.eq f h) (.imp (conditions op f r s g t k u v) (same f s g t u v))
def schema (op : Program 2) : Formula 9 :=
  claim op (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8)
theorem free (op : Program 2) : QuantifierFree (schema op) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _
def vals (f r h s g t k u v : Term n) : Fin 9 → Term n :=
  Fin.cases f (Fin.cases r (Fin.cases h (Fin.cases s (Fin.cases g (Fin.cases t (Fin.cases k (Fin.cases u (Fin.cases v (Fin.elim0)))))))))
set_option maxHeartbeats 800000 in
theorem inst (op : Program 2) (f r h s g t k u v : Term n) :
    (schema op).subst (vals f r h s g t k u v) = claim op f r h s g t k u v := by
  simp only [schema,vals,claim,conditions,same,Walk.entry,Rename.Target.entry,Rename.key,Rename.depth,
    fst,snd,Internal.lower,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst,Fin.cases_zero]
  rfl
def fields : Arguments 2 9 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let i : Program 2 := .proj 0
  let e : Program 2 := .proj 1
  .cons (L (L i)) (.cons (R (L i)) (.cons (L (L (R i))) (.cons (R (L (R i)))
    (.cons (L (R (R i))) (.cons (R (R (R i))) (.cons (L e) (.cons (L (R e)) (.cons (R (R e)) .nil))))))))
def test (op : Program 2) : Program 2 := .comp (Test.code (schema op)) fields
def below (op : Program 2) (k u v i : Term n) := passes (test op) i (env k u v)
def testEq (op : Program 2) (f r h s g t k u v : Term n) :
    Proof Δ (.eq (.binary (test op) (index f r h s g t) (env k u v))
      (.app (Test.code (schema op)) (vals f r h s g t k u v))) := by
  let ys : Fin 2 → Term n := Fin.cases (index f r h s g t) (Fin.cases (env k u v) Fin.elim0)
  have D : Proof Δ (.eq (.app (.proj 0) ys) (index f r h s g t)) := .equation (.proj 0 ys)
  have E : Proof Δ (.eq (.app (.proj 1) ys) (env k u v)) := .equation (.proj 1 ys)
  have A := (unaryComp .leftCode _ ys D).eqTrans (pairFields.left _ _)
  have B := (unaryComp .rightCode _ ys D).eqTrans (pairFields.right _ _)
  have C := (unaryComp .leftCode _ ys B).eqTrans (pairFields.left _ _)
  have F := (unaryComp .rightCode _ ys B).eqTrans (pairFields.right _ _)
  have G := (unaryComp .rightCode _ ys E).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code (schema op)) (xs := argumentTerms ys fields)
    (ys := vals f r h s g t k u v) (.equation (.comp _ fields ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys A).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys A).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys C).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys C).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys F).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys F).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys E).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys G).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys G).eqTrans (pairFields.right _ _))
    (fun i => Fin.elim0 i)))))))))
def earlier (ih : Proof Δ (below op k u v i))
    (lt : Proof Δ (Internal.lower i (.unary .succ (index f r f s g t))))
    (ok : Proof Δ (conditions op f r s g t k u v)) : Proof Δ (same f s g t u v) := by
  have e := (Test.correct _ (free op)).take
    ((testEq op f r f s g t k u v).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at e
  exact .impElim (.impElim e (.refl _)) ok
end Project
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
