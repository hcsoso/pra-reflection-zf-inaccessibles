import TimeTravelZF.LinkVaultSpecialSupportCheckSourceTicks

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
namespace Support
open Birth
namespace Check
namespace Origin
variable {labels shelf zs : Term n}
def label (c ps : Term n) := tagTerm 1 (pair c ps)
def charge (c : Term n) := inc (inc (required (.unary TriggerKeys.embedCode c)))
def insertionFact (N labels f c ps k hole : Term n) :=
  Formula.conj (.eq f hole) (.conj (Internal.lower N (charge c))
    (Travel.slot labels k (label c ps)))

def fact (N labels f tag c ps k : Term n) :=
  Formula.conj (Internal.lower N (required f))
    (.conj (.imp (.eq tag (.numeral 3)) (insertionFact N labels f c ps k (leftHole c)))
    (.conj (.imp (.eq tag (.numeral 4)) (insertionFact N labels f c ps k (rightHole c)))
      (.imp (.eq tag (.numeral 5))
        (.conj (.eq f (colHole (fst c) (snd c))) (Internal.lower N (charge (snd c)))))))

def emptyData (ctx xs a refs : Term n) :=
  Formula.conj (.eq ctx .zero) (.conj (.eq xs .zero) (.conj (.eq a .zero) (.eq refs .zero)))

def check (N labels f l w ctx xs a refs : Term n) :=
  Formula.imp (.eq l .zero) (.conj (emptyData ctx xs a refs)
    (fact N labels f (which w) (Scope.bodyOf w) (Scope.argsOf w) (Exit.key w)))

def model : Formula 7 := fact (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
def test : Formula 9 :=
  check (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8)

theorem simple : QuantifierFree model := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _
theorem basic : QuantifierFree test := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _

def args7 (N g f t c a k : Term n) : Fin 7 → Term n :=
  Fin.cases N (Fin.cases g (Fin.cases f (Fin.cases t (Fin.cases c (Fin.cases a (Fin.cases k Fin.elim0))))))

theorem substFact (N g f t c a k : Term n) :
    model.subst (args7 N g f t c a k) = fact N g f t c a k := by
  simp only [model,args7,fact,insertionFact,leftHole,rightHole,colHole,insMatrix,colMatrix,
    targetJoin,joinCode,tagTerm,neg,push,plus,Internal.lower,charge,inc,required,Travel.slot,label,
    fst,snd,pair,Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_zero,Term.subst_one,
    Term.numeral,Term.subst,Fin.cases_zero]
  rfl

theorem substTest (N g f l w ctx xs a refs : Term n) :
    test.subst (Vault.values N g f l w ctx xs a refs) = check N g f l w ctx xs a refs := by
  simp only [test,Vault.values,check,emptyData,which,Scope.bodyOf,Scope.argsOf,hd,tl,Exit.key,Env.obj,
    fact,insertionFact,leftHole,rightHole,colHole,insMatrix,colMatrix,targetJoin,joinCode,tagTerm,
    neg,push,plus,Internal.lower,charge,inc,required,Travel.slot,label,fst,snd,pair,Formula.subst,
    Term.subst_unary,Term.subst_binary,Term.subst_zero,Term.subst_one,Term.numeral,Term.subst,Fin.cases_zero]
  rfl
end Origin
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
