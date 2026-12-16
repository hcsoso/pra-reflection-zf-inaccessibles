import TimeTravelZF.TripAgreementProofTreeContextPacket

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Context
open Cert (sent)
open Cert.Vault.Special
open Track.Batch (noteAt refAt images)
open Annotation (origin)
variable {ctx xs cs : Term n}

open Inputs (pick)
open Exit (neg)
open Track.Batch (allRows mirrorOut)
variable {ann refs ms : Term n}

def mirrorFormula : Formula 2 := .eq (pointer (fst (snd (.var 0)))) (snd (snd (.var 0)))
def mirror := Test.code mirrorFormula
def linked (ctx cs ms : Term n) := Inputs.aligned mirror .zero ctx cs ms

theorem mirrorSubst (f c z : Term n) :
    mirrorFormula.subst (Inputs.args .zero f c z) =
      Formula.eq (pointer (fst (snd (pair f (pair c z))))) (snd (snd (pair f (pair c z)))) := by
  simp only [mirrorFormula,pointer,details,hd,Inputs.args,fst,snd,Formula.subst,Term.subst_unary,
    Term.subst,Fin.cases_zero]

def mirrorIn (f : Term n) (e : Proof Δ (.eq (pointer c) z)) :
    Proof Δ (Inputs.row mirror .zero f c z) := by
  apply (Test.correct (Inputs.args .zero f c z) (show QuantifierFree mirrorFormula from .eq _ _)).give
  rw [mirrorSubst]
  have a := Annotation.tail (Proof.refl (Δ := Δ) (pair f (pair c z)))
  exact (pointerEq (Annotation.head a)).eqTrans (e.eqTrans (Annotation.tail a).symmEq)

def mirrorRead (ok : Proof Δ (Inputs.row mirror .zero f c z)) :
    Proof Δ (.eq (pointer c) z) := by
  have e := (Test.correct (Inputs.args .zero f c z)
    (show QuantifierFree mirrorFormula from .eq _ _)).take ok
  rw [mirrorSubst] at e
  have a := Annotation.tail (Proof.refl (Δ := Δ) (pair f (pair c z)))
  exact (pointerEq (Annotation.head a)).symmEq.eqTrans (e.eqTrans (Annotation.tail a))

def packetAt (h : Proof Δ (linked ctx cs ms)) (hit : Proof Δ (mem ctx f)) :
    Proof Δ (.eq (pointer (pick ctx cs f)) (pick ctx ms f)) :=
  mirrorRead (.conjRight (.conjRight (Inputs.select h hit)))

def linkedEmpty : Proof Δ (linked .zero .zero .zero) := Inputs.initial _ _

def linkedAdd (old : Proof Δ (linked ctx cs ms)) (e : Proof Δ (.eq (pointer c) z)) (f : Term n) :
    Proof Δ (linked (push f ctx) (push c cs) (push z ms)) :=
  Inputs.extend old (mirrorIn f e)

def linkedKeep (old : Proof Δ (linked ctx cs ms)) (sub : Proof Δ (Travel.sub g ctx)) :
    Proof Δ (linked g (Reindex.subset ctx g cs) (Reindex.subset ctx g ms)) :=
  Inputs.keep old sub

def noteEq (old : Proof Δ (allRows N p s log y q ctx xs ann refs ms))
    (hit : Proof Δ (mem ctx f)) :
    Proof Δ (.eq (noteAt (pick ctx ms f)) (pick ctx ann f)) :=
  (mirrorOut (.conjRight (.conjRight (Inputs.select (Proof.conjLeft (Proof.conjRight old)) hit)))).symmEq

def refEq (old : Proof Δ (allRows N p s log y q ctx xs ann refs ms))
    (hit : Proof Δ (mem ctx f)) :
    Proof Δ (.eq (refAt (pick ctx ms f)) (pick ctx refs f)) :=
  (mirrorOut (.conjRight (.conjRight (Inputs.select (Proof.conjRight (Proof.conjRight old)) hit)))).symmEq

def sameSelection (old : Proof Δ (allRows N p s log y q ctx xs ann refs ms))
    (link : Proof Δ (linked ctx cs ms)) (denied : Proof Δ (mem ctx (neg f))) :
    Proof Δ (.conj (.eq (noteAt (selected ctx cs f)) (pick ctx ann (neg f)))
      (.eq (refAt (selected ctx cs f)) (pick ctx refs (neg f)))) := by
  have e := packetAt link denied
  exact .conjIntro ((mapOne .leftCode e).eqTrans (noteEq old denied))
    ((mapOne .leftCode (mapOne .rightCode e)).eqTrans (refEq old denied))
end Context
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
