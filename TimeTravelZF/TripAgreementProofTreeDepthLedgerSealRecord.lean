import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBodyBirth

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
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace Seal.Records
variable {tape more : Term n}
open Path.Copy (L)

def body (u w f c : Term n) := pair u (pair w (pair f c))

def atTick (labels tape N p s log k u w f x c : Term n) :=
  Formula.conj (Travel.slot (fst s) k u)
    (Body.holds labels tape k N p (view s u) log w f x c)

def row (labels tape N p s log z : Term n) :=
  let data := fst (rhs z)
  let b := snd (rhs z)
  Formula.imp (nonzeroTerm z) (atTick labels tape N p s log (lhs z) (fst b)
    (fst (snd b)) (fst (snd (snd b))) (snd (snd data)) (snd (snd (snd b))))

def schema : Formula 7 := row (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
def values (labels tape N p s log z : Term n) : Fin 7 → Term n :=
  Fin.cases labels (Fin.cases tape (Fin.cases N (Fin.cases p (Fin.cases s
    (Fin.cases log (Fin.cases z Fin.elim0))))))

set_option maxHeartbeats 1000000 in
theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _

set_option maxHeartbeats 1800000 in
theorem inst (labels tape N p s log z : Term n) :
    schema.subst (values labels tape N p s log z) = row labels tape N p s log z := by
  simp only [schema,row,atTick,nonzeroTerm,Formula.neg,Body.holds,Context.checks,Context.base,ProofTree.config,Inspect.aligned,
    Deep.ok,Deep.value,TreeCheck.aligned,Physical.aligned,Tree.aligned,Inputs.aligned,Inputs.passes,
    Inputs.bad,bundle,Travel.slot,view,lhs,rhs,tl,fst,snd,pair,push,size,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst]
  all_goals rfl

def params (labels tape N p s log : Term n) := pair (pair labels tape) (ProofTree.config N p s log)
def fields : Arguments 2 7 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let a := L (.proj 1)
  let b := R (.proj 1)
  .cons (L a) (.cons (R a) (.cons (L b) (.cons (L (R b))
    (.cons (L (R (R b))) (.cons (R (R (R b))) (.cons (.proj 0) .nil))))))

def inspect : Program 2 := .comp (Test.code schema) fields

def equation (labels tape N p s log z : Term n) :
    Proof Δ (.eq (.binary inspect z (params labels tape N p s log))
      (.app (Test.code schema) (values labels tape N p s log z))) := by
  let ts := Path.binaryArgs z (params labels tape N p s log)
  have a : Proof Δ (.eq (.app (.proj 0) ts) z) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (params labels tape N p s log)) := .equation (.proj 1 ts)
  have cfg := Path.Copy.R b
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ts fields)
    (ys := values labels tape N p s log z) (.equation (.comp _ fields ts)) ?_
  exact consEq (L (L b)) (consEq (Path.Copy.R (L b)) (consEq (L cfg) (consEq (L (Path.Copy.R cfg))
    (consEq (L (Path.Copy.R (Path.Copy.R cfg))) (consEq (Path.Copy.R (Path.Copy.R (Path.Copy.R cfg))) (consEq a (fun i => Fin.elim0 i)))))))

def encode (h : Proof Δ (row labels tape N p s log z)) :
    Proof Δ (Entries.valid inspect (params labels tape N p s log) z) := by
  rw [← inst] at h
  exact (equation _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give h)

def decode (h : Proof Δ (Entries.valid inspect (params labels tape N p s log) z)) :
    Proof Δ (row labels tape N p s log z) := by
  rw [← inst]
  exact (Test.correct _ free).take ((equation _ _ _ _ _ _ _).symmEq.eqTrans h)

def valid (labels tape N p s log : Term n) :=
  Entries.allAt inspect tape (params labels tape N p s log)

end Seal.Records
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
