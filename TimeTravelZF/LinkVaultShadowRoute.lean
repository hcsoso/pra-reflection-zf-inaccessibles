import TimeTravelZF.LinkVaultShadowCut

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
namespace Frozen
open Correspondence
local notation "numeric" => Library.Partial.Walk.code
namespace Shadow
variable {q e : Term n}
namespace Route
variable {send : Bool}
def image (send : Bool) (a u j c h : Term n) :=
  if send then Transport.tree a u j c h else Retype.tree c h

def index (c h z : Term n) := pair (Transport.address c h) z
def claim (send : Bool) (s w a u j c h z : Term n) :=
  Formula.imp (Cert.valid s w (formula c) (physical c) c)
    (.imp (compatible (formula c) h)
      (.imp (valid (hd z) c z) (valid (hd z) (image send a u j c h) z)))
def schema (send : Bool) : Formula 8 :=
  claim send (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)
theorem free (send : Bool) : QuantifierFree (schema send) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _
def vals (s w a u j c h z : Term n) : Fin 8 → Term n :=
  Fin.cases s (Fin.cases w (Fin.cases a (Fin.cases u (Fin.cases j
    (Fin.cases c (Fin.cases h (Fin.cases z Fin.elim0)))))))

theorem inst (send : Bool) (s w a u j c h z : Term n) :
    (schema send).subst (vals s w a u j c h z) = claim send s w a u j c h z := by
  cases send <;> simp only [schema,vals,claim,Cert.valid,Cert.value,Cert.matchesAt,node,
    Cert.header,note,pointer,details,formula,physical,valid,child,stamped,value,image,
    Transport.tree,Retype.tree,Transport.address,Transport.request,compatible,Links.shape,
    Denials.rank,lhs,rhs,hd,tl,fst,snd,pair,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_one,Term.subst_zero,Term.subst,Fin.cases_zero,Bool.false_eq_true,ite_false,ite_true] <;> rfl

def selectors : Arguments 2 8 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let b : Program 2 := .proj 1
  let i : Program 2 := .proj 0
  .cons (L b) (.cons (L (R b)) (.cons (L (R (R b))) (.cons (L (R (R (R b))))
    (.cons (R (R (R (R b)))) (.cons (L (L i)) (.cons (R (L i)) (.cons (R i) .nil)))))))

def test (send : Bool) : Program 2 := .comp (Test.code (schema send)) selectors
def below (send : Bool) (s w a u j i : Term n) := passes (test send) i (Retype.env s w a u j)

def testEq (send : Bool) (s w a u j c h z : Term n) :
    Proof Δ (.eq (.binary (test send) (index c h z) (Retype.env s w a u j))
      (.app (Test.code (schema send)) (vals s w a u j c h z))) := by
  let ys : Fin 2 → Term n := Fin.cases (index c h z) (Fin.cases (Retype.env s w a u j) Fin.elim0)
  have idx : Proof Δ (.eq (.app (.proj 0) ys) (index c h z)) := .equation (.proj 0 ys)
  have addr := (unaryComp .leftCode _ ys idx).eqTrans (pairFields.left _ _)
  have q0 : Proof Δ (.eq (.app (.proj 1) ys) (Retype.env s w a u j)) := .equation (.proj 1 ys)
  have q1 := (unaryComp .rightCode _ ys q0).eqTrans (pairFields.right _ _)
  have q2 := (unaryComp .rightCode _ ys q1).eqTrans (pairFields.right _ _)
  have q3 := (unaryComp .rightCode _ ys q2).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code (schema send)) (xs := argumentTerms ys selectors)
    (ys := vals s w a u j c h z) (.equation (.comp _ selectors ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys q0).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys q1).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys q2).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys q3).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys q3).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys addr).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys addr).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .rightCode _ ys idx).eqTrans (pairFields.right _ _))
      (fun i => Fin.elim0 i))))))))
end Route
end Shadow
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
