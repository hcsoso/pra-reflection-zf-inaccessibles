import TimeTravelZF.TripAgreementProofTreeDepthLedgerShift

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

namespace Block

def entry (labels s a i : Term n) :=
  Formula.conj (validAt (count s) (plus a i)) (tagged labels s (plus a i) (row i))
def schema : Formula 4 := entry (.var 0) (.var 1) (.var 2) (.var 3)
theorem free : QuantifierFree schema := .conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))
def values (labels s a i : Term n) : Fin 4 → Term n :=
  Fin.cases labels (Fin.cases s (Fin.cases a (Fin.cases i Fin.elim0)))
theorem inst (labels s a i : Term n) :
    schema.subst (values labels s a i) = entry labels s a i := by
  simp only [schema,entry,validAt,count,dots,size,Internal.lower,plus,tagged,flagAt,timeAt,
    point,Travel.stamp,fst,snd,Travel.slot,Env.get,row,tagTerm,Formula.subst,Term.subst_unary,
    Term.subst_binary,Term.subst_zero,Term.numeral,Term.subst]
  all_goals rfl

def config (labels s a : Term n) := pair labels (pair s a)
def fields : Arguments 2 4 :=
  let cfg := Program.proj (n := 2) 1
  let rest := rightCode.apply₁ cfg
  .cons (leftCode.apply₁ cfg) (.cons (leftCode.apply₁ rest)
    (.cons (rightCode.apply₁ rest) (.cons (.proj 0) .nil)))
def test : Program 2 := .comp (Test.code schema) fields
def valid (labels s a k : Term n) := Inputs.passes test (.unary .succ k) (config labels s a)
def equation (labels s a i : Term n) :
    Proof Δ (.eq (.binary test i (config labels s a)) (.app (Test.code schema) (values labels s a i))) := by
  let ts := Path.binaryArgs i (config labels s a)
  have e : Proof Δ (.eq (.app (.proj 1) ts) (config labels s a)) := .equation (.proj 1 ts)
  have r := Path.Copy.R e
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ts fields)
    (ys := values labels s a i) (.equation (.comp _ fields ts)) ?_
  exact consEq (Path.Copy.L e) (consEq (Path.Copy.L r) (consEq (Path.Copy.R r)
    (consEq (.equation (.proj 0 ts)) (fun j => Fin.elim0 j))))

def read (h : Proof Δ (valid labels s a k)) (lt : Proof Δ (Internal.lower k i)) :
    Proof Δ (entry labels s a i) := by
  rw [← inst]
  exact (Test.correct _ free).take ((equation _ _ _ _).symmEq.eqTrans (Inputs.read h (incBound lt)))

def give (h : Proof Δ (entry labels s a i)) :
    Proof Δ (Inputs.ok test i (config labels s a)) := by
  rw [← inst] at h
  exact (equation _ _ _ _).eqTrans ((Test.correct _ free).give h)

def shorten (h : Proof Δ (valid labels s a k)) (lt : Proof Δ (Internal.lower k i)) :
    Proof Δ (valid labels s a i) :=
  .impElim (Inputs.monotone test (.unary .succ i) (config labels s a)
    (.binary .sub (.unary .succ k) (.unary .succ i)))
    ((mapTwo (Inputs.check test) (incBound lt) (.refl _)).eqTrans h)
end Block
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
