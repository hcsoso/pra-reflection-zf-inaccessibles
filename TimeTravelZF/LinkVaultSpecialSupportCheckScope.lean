import TimeTravelZF.LinkVaultSpecialSupportCheckCopy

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
namespace Scope

def argsOf (w : Term n) := tl (Env.obj w)
def bodyOf (w : Term n) := tl (fst w)
def oneArg (v ps c : Term n) :=
  Formula.conj (Env.live v ps) (fitsAt (inc (size ps)) c)
def twoArgs (v ps arg : Term n) :=
  Formula.conj (Env.live (.unary .pred v) ps)
    (.conj (Inputs.inRange ps (fst arg)) (fitsAt (inc (inc (size ps))) (snd arg)))

def form (v ps tag body : Term n) :=
  Formula.conj (.imp (Formula.eq tag (.numeral 3)).neg
      (.imp (Formula.eq tag (.numeral 4)).neg (.eq tag (.numeral 5))))
    (.conj (.imp (.eq tag (.numeral 3)) (oneArg v ps body))
    (.conj (.imp (.eq tag (.numeral 4)) (oneArg v ps body))
      (.imp (.eq tag (.numeral 5)) (twoArgs v ps body))))

def shape (w : Term n) :=
  Formula.conj (nonzeroTerm (Env.obj w))
    (.conj (.eq (fst (snd (snd w))) .zero)
    (.conj (.eq (Env.nums w) .zero)
      (form (rep w) (argsOf w) (which w) (bodyOf w))))

def model : Formula 4 := form (.var 0) (.var 1) (.var 2) (.var 3)
def test : Formula 1 := shape (.var 0)

theorem simple : QuantifierFree model := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _
theorem basic : QuantifierFree test := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _

def values (v ps tag body : Term n) : Fin 4 → Term n :=
  Fin.cases v (Fin.cases ps (Fin.cases tag (Fin.cases body Fin.elim0)))

theorem substForm (v ps tag body : Term n) :
    model.subst (values v ps tag body) = form v ps tag body := by
  simp only [model,values,form,Formula.neg,oneArg,twoArgs,Env.live,Env.peak,fitsAt,nonzeroTerm,
    Inputs.inRange,Internal.lower,inc,size,fst,snd,Formula.subst,Term.subst_unary,Term.subst_binary,
    Term.subst_zero,Term.numeral,Term.subst,Fin.cases_zero]
  rfl

theorem substTest (w : Term n) :
    test.subst (Fin.cases w Fin.elim0) = shape w := by
  simp only [test,shape,rep,argsOf,which,bodyOf,hd,tl,Env.obj,Env.nums,form,Formula.neg,oneArg,
    twoArgs,Env.live,Env.peak,fitsAt,nonzeroTerm,Inputs.inRange,Internal.lower,inc,size,fst,snd,
    Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_zero,Term.numeral,Term.subst,Fin.cases_zero]

def build (w k : Term n) (m : Nat) (ok : Proof Δ (form v (Env.obj w) (.numeral m) c)) :
    Proof Δ (shape (Env.saved w v (pair (tagTerm m c) k))) := by
  have obj := Env.saveEq (Δ := Δ) w v (pair (tagTerm m c) k)
  have args := (mapOne .rightCode (mapOne .pred (.conjLeft obj))).eqTrans (tailEq _ _)
  have body := (mapOne .rightCode (mapOne .pred (savedKind (Δ := Δ) w v (tagTerm m c) k))).eqTrans (tailEq _ _)
  have data := Annotation.head (Annotation.tail (Annotation.tail (savedEq (Δ := Δ) w v (tagTerm m c) k)))
  refine .conjIntro (liveEq (Proof.conjLeft obj).symmEq (nodeLive _ _))
    (.conjIntro data (.conjIntro (.conjRight obj) ?_))
  rw [← substForm] at ok ⊢
  exact Annotation.transport simple (consEq (savedRep _ _ _ _).symmEq
    (consEq args.symmEq (consEq (savedTag _ _ _ _ _).symmEq
      (consEq body.symmEq (fun q => Fin.elim0 q))))) ok

end Scope
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
