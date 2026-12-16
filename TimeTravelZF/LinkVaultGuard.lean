import TimeTravelZF.LinkVaultCorrespondenceLift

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
def rule (w f t r : Term n) :=
  Formula.imp (.eq (hd f) (.numeral 8))
    (agreement w (Annotation.frame t) (tl f) (sourceF r))
def schema : Formula 2 :=
  rule (.var 1) (fst (.var 0)) (fst (snd (.var 0))) (snd (snd (.var 0)))
theorem free : QuantifierFree schema := .imp (.eq _ _) (.eq _ _)
def test := Test.code schema

theorem instantiate (w y : Term n) :
    schema.subst (Fin.cases y (Fin.cases w Fin.elim0)) =
      rule w (fst y) (fst (snd y)) (snd (snd y)) := by
  simp only [schema, rule, agreement, Library.Partial.Walk.code, Env.nums,
    Annotation.frame, sourceF, fst, snd, hd, tl, Formula.subst, Term.subst_binary,
    Term.subst_unary, Term.numeral, Term.subst_zero, Term.subst, Fin.cases_zero]
  rfl

def relabel (ef : Proof Δ (.eq f x)) (et : Proof Δ (.eq t y)) (er : Proof Δ (.eq r z))
    (ok : Proof Δ (rule w f t r)) : Proof Δ (rule w x y z) := by
  have h := mapOne .leftCode (mapOne .pred ef)
  have body := mapOne .rightCode (mapOne .pred ef)
  have frame := mapOne .leftCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (et))))))))))
  have src := mapOne .leftCode (mapOne .rightCode er)
  have lhs := mapTwo (Library.Partial.Walk.run true) body (.refl (Env.nums w))
  have rhs := mapTwo (Library.Partial.Walk.run true) src
    (mapOne .rightCode (mapOne bindings frame))
  refine .impIntro ?_
  have eq := Proof.impElim (PRA.under _ ok) ((PRA.under _ h).eqTrans assumeEq)
  exact (PRA.under _ lhs.symmEq).eqTrans (eq.eqTrans (PRA.under _ rhs))

def give (ok : Proof Δ (rule w f t r)) : Proof Δ (row test w f t r) := by
  let data := pair f (pair t r)
  apply (Test.correct (Fin.cases data (Fin.cases w Fin.elim0)) free).give
  rw [instantiate]
  have e := Proof.refl (Δ := Δ) data
  exact relabel (Annotation.head e).symmEq (Annotation.head (Annotation.tail e)).symmEq
    (Annotation.tail (Annotation.tail e)).symmEq ok

def take (ok : Proof Δ (row test w f t r)) : Proof Δ (rule w f t r) := by
  let data := pair f (pair t r)
  have a := (Test.correct (Fin.cases data (Fin.cases w Fin.elim0)) free).take ok
  rw [instantiate] at a
  have e := Proof.refl (Δ := Δ) data
  exact relabel (Annotation.head e) (Annotation.head (Annotation.tail e))
    (Annotation.tail (Annotation.tail e)) a

def live (w ctx a refs : Term n) :=
  Formula.conj (Library.Eval.sound w ctx) (aligned test w ctx a refs)
def initial (w : Term n) : Proof Δ (live w .zero .zero .zero) :=
  .conjIntro (Library.Eval.empty _) (Inputs.initial _ _)

def select (ok : Proof Δ (live w ctx a refs)) (hit : Proof Δ (mem ctx (neg f))) :
    let t := pick ctx a (neg f)
    let r := pick ctx refs (neg f)
    Proof Δ (agreement w (Annotation.frame t) f (sourceF r)) := by
  have e := take (Proof.conjRight (Proof.conjRight (Inputs.select (Proof.conjRight ok) hit)))
  exact (mapTwo (Library.Partial.Walk.run true) (tailEq (.numeral 8) f).symmEq (.refl _)).eqTrans
    (.impElim e (headEq _ _))

def restrict (ok : Proof Δ (live w ctx a refs)) (sub : Proof Δ (Travel.sub h ctx)) :
    Proof Δ (live w h (Reindex.subset ctx h a) (Reindex.subset ctx h refs)) :=
  .conjIntro (Library.Eval.restrict (.conjLeft ok) sub) (Inputs.keep (.conjRight ok) sub)
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
