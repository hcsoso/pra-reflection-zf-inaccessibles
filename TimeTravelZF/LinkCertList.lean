import TimeTravelZF.LinkCertPair

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
def schemaRow : Formula 5 :=
  valid (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
theorem freeRow : QuantifierFree schemaRow := .conj (.eq _ _) (.eq _ _)

theorem instRow (s w f x c : Term n) :
    schemaRow.subst (Links.values s w f x c) = valid s w f x c := by
  simp only [schemaRow,Links.values,valid,value,matchesAt,node,header,note,pointer,
    details,lhs,rhs,fst,snd,hd,tl,pair,Formula.subst,Term.subst_one,Term.subst_binary,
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

def covers (s w ctx xs cs : Term n) := aligned testRow (pair s w) ctx xs cs

def addHead (old : Proof Δ (covers s w ctx xs kids)) (ok : Proof Δ (valid s w f x c)) :
    Proof Δ (covers s w (push f ctx) (push x xs) (push c kids)) := by
  rw [← instRow] at ok
  exact Inputs.extend old ((rowEq _ _ _ _ _).eqTrans ((Test.correct _ freeRow).give ok))

def lookup (old : Proof Δ (covers s w ctx xs kids)) (hit : Proof Δ (mem ctx f)) :
    Proof Δ (valid s w f (Exit.get ctx xs f) (pick ctx kids f)) := by
  have found := select old hit
  have entry := (Test.correct _ freeRow).take
    ((rowEq s w f (pick ctx xs f) (pick ctx kids f)).symmEq.eqTrans (.conjRight (.conjRight found)))
  rw [instRow] at entry
  exact relabel (.refl _) (getEq (Proof.conjLeft found)).symmEq entry

def openList (old : Proof Δ (covers s w ctx xs kids)) (hit : Proof Δ (mem ctx (tagTerm 9 d))) :
    let c := pick ctx kids (tagTerm 9 d)
    Proof Δ (covers s w (push (fst d) (push (snd d) ctx)) (projected ctx xs d)
      (push (lhs c) (push (rhs c) kids))) := by
  have h := Proof.conjRight (split (lookup old hit))
  exact addHead (addHead old (.conjRight h)) (.conjLeft h)
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
