import TimeTravelZF.LinkVaultShadowChildren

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
open Source.Quote Library.Encode
variable {A B : F} {Γ : Ctx}
def schemaRow : Formula 5 :=
  valid (numeric (.var 0) (.var 2)) (.var 3) (.var 4)
theorem freeRow : QuantifierFree schemaRow := .conj (.eq _ _) (.eq _ _)

theorem instRow (s w f x c : Term n) :
    schemaRow.subst (Links.values s w f x c) = valid (numeric s f) x c := by
  simp only [schemaRow,Links.values,valid,value,child,stamped,node,Library.Partial.Walk.code,Env.nums,
    lhs,rhs,tl,pair,Formula.subst,Term.subst_zero,Term.subst_one,Term.subst_binary,
    Term.subst_unary,Term.subst,Fin.cases_zero]
  rfl

def testRow : Program 2 := .comp (Test.code schemaRow) Links.fields
def rowEq (s w f x c : Term n) :
    Proof Δ (.eq (.binary testRow (pair f (pair x c)) (pair s w))
      (.app (Test.code schemaRow) (Links.values s w f x c))) := by
  let ys := args (pair s w) f x c
  have data : Proof Δ (.eq (.app (.proj 0) ys) (pair f (pair x c))) := .equation (.proj 0 ys)
  have base : Proof Δ (.eq (.app (.proj 1) ys) (pair s w)) := .equation (.proj 1 ys)
  have info := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code schemaRow) (xs := argumentTerms ys Links.fields)
    (ys := Links.values s w f x c) (.equation (.comp _ Links.fields ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys base).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys base).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys info).eqTrans (pairFields.right _ _))
      (fun i => Fin.elim0 i)))))


def covers (w ctx kids zs : Term n) := aligned testRow (pair w .zero) ctx kids zs

variable {zs : Term n}
def put (ok : Proof Δ (valid (numeric w f) c z)) :
    Proof Δ (row testRow (pair w .zero) f c z) := by
  rw [← instRow w .zero] at ok
  exact (rowEq _ _ _ _ _).eqTrans ((Test.correct _ freeRow).give ok)

def get (ok : Proof Δ (row testRow (pair w .zero) f c z)) :
    Proof Δ (valid (numeric w f) c z) := by
  have h := (Test.correct _ freeRow).take ((rowEq _ _ _ _ _).symmEq.eqTrans ok)
  rw [instRow] at h
  exact h

def add (old : Proof Δ (covers w ctx kids zs)) (ok : Proof Δ (valid (numeric w f) c z)) :
    Proof Δ (covers w (push f ctx) (push c kids) (push z zs)) :=
  Inputs.extend old (put ok)

def lookup (old : Proof Δ (covers w ctx kids zs)) (hit : Proof Δ (mem ctx f)) :
    Proof Δ (valid (numeric w f) (pick ctx kids f) (pick ctx zs f)) :=
  get (.conjRight (.conjRight (Inputs.select old hit)))

def move (eq : Proof Δ (.eq (Env.nums v) (Env.nums w)))
    (old : Proof Δ (row testRow (pair w .zero) f c z)) :
    Proof Δ (row testRow (pair v .zero) f c z) :=
  put (change (Frozen.codeEq eq.symmEq (.refl _)) (get old))

def reframe (eq : Proof Δ (.eq (Env.nums v) (Env.nums w)))
    (old : Proof Δ (covers w ctx kids zs)) : Proof Δ (covers v ctx kids zs) :=
  Inputs.build (.conjLeft old) (.conjLeft (.conjRight old))
    (.impIntro (move (PRA.under _ eq) (atRow (PRA.under _ old) assumeEq)))
end Shadow
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
