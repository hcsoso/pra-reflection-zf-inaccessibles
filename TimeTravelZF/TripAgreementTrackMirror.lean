import TimeTravelZF.TripAgreementTrackFields

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Track
open Inputs Inputs.Archive Inputs.Archive.Links Inputs.Archive.Links.Cert
open Inputs.Archive.Links.Cert.Vault.Special
open Inputs.Archive.Links.Cert.Vault.Special.Support (clock)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check (header)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check.Origin
open Funding (required)
variable {log book vault shelf labels key : Term n}

open Exit Reindex Lowering Placement Funding Annotation
namespace Batch
variable {ctx xs ann refs ms tag : Term n}

def partAt (ref : Bool) (z : Term n) := match ref with
  | true => refAt z
  | false => noteAt z
def mirrorFormula (ref : Bool) : Formula 2 :=
  .eq (fst (snd (.var 0))) (partAt ref (snd (snd (.var 0))))
def mirror (ref : Bool) := Test.code (mirrorFormula ref)

theorem mirrorSubst (ref : Bool) (d a z : Term n) :
    (mirrorFormula ref).subst (Inputs.args .zero d a z) =
      Formula.eq (fst (snd (pair d (pair a z)))) (partAt ref (snd (snd (pair d (pair a z))))) := by
  cases ref <;> simp only [mirrorFormula,partAt,noteAt,refAt,Inputs.args,fst,snd,
    Formula.subst,Term.subst_unary,Term.subst,Fin.cases_zero] <;> rfl

def mirrorEq (ref : Bool) (d a z : Term n) :
    Proof Δ (.eq (partAt ref (snd (snd (pair d (pair a z))))) (partAt ref z)) := by
  have e := Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) (pair d (pair a z))))
  cases ref
  · exact mapOne .leftCode e
  · exact mapOne .leftCode (mapOne .rightCode e)

def mirrorIn (ref : Bool) (d : Term n) (eq : Proof Δ (.eq a (partAt ref z))) :
    Proof Δ (row (mirror ref) .zero d a z) := by
  apply (Test.correct (Inputs.args .zero d a z) (show QuantifierFree (mirrorFormula ref) from .eq _ _)).give
  rw [mirrorSubst]
  exact (Annotation.head (Annotation.tail (Proof.refl (pair d (pair a z))))).eqTrans
    (eq.eqTrans (mirrorEq _ _ _ _).symmEq)

def mirrorOut {ref : Bool} (ok : Proof Δ (row (mirror ref) .zero d a z)) :
    Proof Δ (.eq a (partAt ref z)) := by
  have e := (Test.correct (Inputs.args .zero d a z)
    (show QuantifierFree (mirrorFormula ref) from .eq _ _)).take ok
  rw [mirrorSubst] at e
  exact (Annotation.head (Annotation.tail (Proof.refl (pair d (pair a z))))).symmEq.eqTrans
    (e.eqTrans (mirrorEq _ _ _ _))

def allRows (N p s log y q ctx xs ann refs ms : Term n) :=
  Formula.conj (aligned testAt (baseAt N p s log y q) ctx xs ms)
    (.conj (aligned (mirror false) .zero ctx ann ms) (aligned (mirror true) .zero ctx refs ms))

def empty (N p s log y q : Term n) :
    Proof Δ (allRows N p s log y q .zero .zero .zero .zero .zero) :=
  .conjIntro (Inputs.initial _ _) (.conjIntro (Inputs.initial _ _) (Inputs.initial _ _))

def restrict (old : Proof Δ (allRows N p s log y q ctx xs ann refs ms))
    (sub : Proof Δ (Travel.sub h ctx)) :
    Proof Δ (allRows N p s log y q h (Reindex.subset ctx h xs) (Reindex.subset ctx h ann)
      (Reindex.subset ctx h refs) (Reindex.subset ctx h ms)) :=
  .conjIntro (Inputs.keep (.conjLeft old) sub)
    (.conjIntro (Inputs.keep (.conjLeft (.conjRight old)) sub)
      (Inputs.keep (.conjRight (.conjRight old)) sub))
end Batch
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
