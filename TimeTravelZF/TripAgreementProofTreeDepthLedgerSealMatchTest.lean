import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealMatchOpen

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

namespace Seal.Match
open Support.Check.Origin (insMatrix label)

variable {tape bound e ps : Term n}

def row (labels N z : Term n) :=
  let data := fst (rhs z)
  let b := snd (rhs z)
  Formula.imp (nonzeroTerm z) (atPage labels N (fst b) (fst data) (fst (snd data))
    (fst (snd b)) (fst (snd (snd b))))

def schema : Formula 3 := row (.var 0) (.var 1) (.var 2)
def values (labels N z : Term n) : Fin 3 → Term n :=
  Fin.cases labels (Fin.cases N (Fin.cases z Fin.elim0))

theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _

set_option maxHeartbeats 1200000 in
theorem inst (labels N z : Term n) : schema.subst (values labels N z) = row labels N z := by
  simp only [schema,row,nonzeroTerm,Formula.neg,atPage,index,sourceCode,arguments,Travel.stamp,Travel.slot,Support.point,Travel.dot,
    Env.get,Env.live,Env.peak,Env.obj,Env.nums,Support.Check.Origin.label,insMatrix,validAt,width,pastDown,mem,
    Internal.lower,indices,lhs,rhs,tl,fst,snd,pair,push,tagTerm,size,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.numeral,Term.subst]
  all_goals rfl

def fields : Arguments 2 3 :=
  .cons (leftCode.apply₁ (.proj 1)) (.cons (rightCode.apply₁ (.proj 1)) (.cons (.proj 0) .nil))
def inspect : Program 2 := .comp (Test.code schema) fields
def equation (labels N z : Term n) :
    Proof Δ (.eq (.binary inspect z (pair labels N)) (.app (Test.code schema) (values labels N z))) := by
  let ts := Path.binaryArgs z (pair labels N)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (pair labels N)) := .equation (.proj 1 ts)
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ts fields)
    (ys := values labels N z) (.equation (.comp _ fields ts)) ?_
  exact consEq (Path.Copy.L b) (consEq (Path.Copy.R b)
    (consEq (.equation (.proj 0 ts)) (fun i => Fin.elim0 i)))

def encode (h : Proof Δ (row labels N z)) : Proof Δ (Entries.valid inspect (pair labels N) z) := by
  rw [← inst] at h
  exact (equation _ _ _).eqTrans ((Test.correct _ free).give h)

def decode (h : Proof Δ (Entries.valid inspect (pair labels N) z)) : Proof Δ (row labels N z) := by
  rw [← inst]
  exact (Test.correct _ free).take ((equation _ _ _).symmEq.eqTrans h)

def valid (labels tape N : Term n) := Entries.allAt inspect tape (pair labels N)

def move (E : Extends labels next) (h : Proof Δ (valid labels tape N)) :
    Proof Δ (valid next tape N) := by
  refine Entries.move h ?_
  intro Γ z old
  exact encode (.impIntro (extend E (.impElim (PRA.under _ (decode old)) (branchAssumption _))))

def emptyRow (labels N : Term n) : Proof Δ (Entries.valid inspect (pair labels N) .zero) :=
  encode (.impIntro (.absurd (.impElim (branchAssumption _) (.refl _))))

def start (N : Term n) : Proof Δ (valid seedLabels seedLabels N) := by
  have eq := (snocCons (Δ := Δ) .zero .zero .zero).eqTrans
    (mapTwo .nodeCode (.refl _) (snocNil _))
  exact Color.Boards.castEntries eq.symmEq
    (Entries.append (Color.Boards.single (emptyRow _ _)) (emptyRow _ _))

def advance (k : Term n) (E : Extends labels next) (h : Proof Δ (valid labels tape N)) :
    Proof Δ (valid next (Support.Check.Origin.next tape k) N) :=
  Records.padAll _ (emptyRow _ _) (Records.padAll _ (emptyRow _ _) (move E h))

end Seal.Match
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
