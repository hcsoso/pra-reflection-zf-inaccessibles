import TimeTravelZF.LinkVaultShadowCall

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
def addr (f r g t : Term n) := pair (pair f r) (pair g t)
def key (f r t : Term n) := addr f r f t
def guard (f r t u v : Term n) :=
  Formula.conj (Internal.lower r f) (.conj (Internal.lower (fst u) r)
    (.conj (Internal.lower t f) (.conj (Internal.lower (fst v) t)
      (.conj (.eq (Rename.depth u r) (Rename.depth v t)) (.eq (snd u) (snd v))))))
def agreesAt (src : Bool) (f r t u v : Term n) :=
  Formula.eq (Library.Partial.Walk.entry src f r u) (Library.Partial.Walk.entry src f t v)
def claim (src : Bool) (f r g t u v : Term n) :=
  Formula.imp (.eq f g) (.imp (guard f r t u v) (agreesAt src f r t u v))

def schema (src : Bool) : Formula 6 := claim src (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
theorem free (src : Bool) : QuantifierFree (schema src) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _
def vals (f r g t u v : Term n) : Fin 6 → Term n :=
  Fin.cases f (Fin.cases r (Fin.cases g (Fin.cases t (Fin.cases u (Fin.cases v Fin.elim0)))))
theorem inst (src : Bool) (f r g t u v : Term n) :
    (schema src).subst (vals f r g t u v) = claim src f r g t u v := by
  simp only [schema,vals,claim,guard,agreesAt,Library.Partial.Walk.entry,Rename.key,Rename.depth,fst,snd,Internal.lower,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst,Fin.cases_zero]
  rfl

def fields : Arguments 2 6 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let i : Program 2 := .proj 0
  let e : Program 2 := .proj 1
  .cons (L (L i)) (.cons (R (L i)) (.cons (L (R i)) (.cons (R (R i))
    (.cons (L e) (.cons (R e) .nil)))))
def test (src : Bool) : Program 2 := .comp (Test.code (schema src)) fields
def below (src : Bool) (u v i : Term n) := passes (test src) i (pair u v)
def testEq (src : Bool) (f r g t u v : Term n) :
    Proof Δ (.eq (.binary (test src) (addr f r g t) (pair u v))
      (.app (Test.code (schema src)) (vals f r g t u v))) := by
  let ys : Fin 2 → Term n := Fin.cases (addr f r g t) (Fin.cases (pair u v) Fin.elim0)
  have data : Proof Δ (.eq (.app (.proj 0) ys) (addr f r g t)) := .equation (.proj 0 ys)
  have env : Proof Δ (.eq (.app (.proj 1) ys) (pair u v)) := .equation (.proj 1 ys)
  have L := (unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _)
  have B := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code (schema src)) (xs := argumentTerms ys fields)
    (ys := vals f r g t u v) (.equation (.comp _ fields ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys L).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys L).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys B).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys B).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys env).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys env).eqTrans (pairFields.right _ _))
      (fun i => Fin.elim0 i))))))

def earlier (ih : Proof Δ (below src u v i))
    (lt : Proof Δ (Internal.lower i (.unary .succ (key f r t))))
    (ok : Proof Δ (guard f r t u v)) : Proof Δ (agreesAt src f r t u v) := by
  have e := (Test.correct _ (free src)).take
    ((testEq src f r f t u v).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at e
  exact .impElim (.impElim e (.refl _)) ok
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
