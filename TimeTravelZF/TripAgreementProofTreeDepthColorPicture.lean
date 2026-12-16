import TimeTravelZF.TripAgreementProofTreeDepthColorTrip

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
namespace Color
open Ledger (related)

namespace Picture

def page (s a : Term n) := Env.get (fst s) (Travel.stamp a)
def entry (s a i : Term n) := link s (page s a) i (Env.get (history a) i)
def schema : Formula 3 := entry (.var 0) (.var 1) (.var 2)
theorem free : QuantifierFree schema :=
  .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
def values (s a i : Term n) : Fin 3 → Term n :=
  Fin.cases s (Fin.cases a (Fin.cases i Fin.elim0))
theorem inst (s a i : Term n) : schema.subst (values s a i) = entry s a i := by
  simp only [schema,entry,page,link,view,pair,width,validAt,count,size,dots,Internal.lower,
    related,Ledger.flagAt,Ledger.timeAt,Ledger.point,Env.get,Travel.stamp,history,fst,snd,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst]
  all_goals rfl

def args : Arguments 2 3 :=
  .cons (leftCode.apply₁ (.proj 1)) (.cons (rightCode.apply₁ (.proj 1)) (.cons (.proj 0) .nil))
def test : Program 2 := .comp (Test.code schema) args
def valid (s a : Term n) := Formula.conj (inRange (fst s) (Travel.stamp a))
  (Inputs.passes test (size (history a)) (pair s a))
def equation (s a i : Term n) :
    Proof Δ (.eq (.binary test i (pair s a)) (.app (Test.code schema) (values s a i))) := by
  let ts := Path.binaryArgs i (pair s a)
  have e : Proof Δ (.eq (.app (.proj 1) ts) (pair s a)) := .equation (.proj 1 ts)
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ts args)
    (ys := values s a i) (.equation (.comp _ args ts)) ?_
  exact consEq (Path.Copy.L e) (consEq (Path.Copy.R e)
    (consEq (.equation (.proj 0 ts)) (fun j => Fin.elim0 j)))

def read (h : Proof Δ (valid s a)) (lt : Proof Δ (inRange (history a) i)) :
    Proof Δ (entry s a i) := by
  rw [← inst]
  exact (Test.correct _ free).take ((equation _ _ _).symmEq.eqTrans (Inputs.read (.conjRight h) lt))

def give (h : Proof Δ (entry s a i)) : Proof Δ (Inputs.ok test i (pair s a)) := by
  rw [← inst] at h
  exact (equation _ _ _).eqTrans ((Test.correct _ free).give h)

def build (lt : Proof Δ (inRange (fst s) (Travel.stamp a)))
    (h : ∀ {P : Formula n} {i : Term n}, Proof (P :: Δ) (inRange (history a) i) →
      Proof (P :: Δ) (entry s a i)) : Proof Δ (valid s a) :=
  .conjIntro lt (Inputs.certify (.impIntro (give (h assumeEq))))

def allSchema : Formula 2 := valid (.var 1) (.var 0)
theorem allFree : QuantifierFree allSchema := .conj (.eq _ _) (.eq _ _)
theorem allInst (s a : Term n) :
    allSchema.subst (Path.binaryArgs a s) = valid s a := by
  simp only [allSchema,valid,inRange,Inputs.passes,Inputs.bad,Travel.stamp,history,Internal.lower,
    fst,snd,size,pair,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
  all_goals rfl

def all (s : Term n) := Entries.allAt (Test.code allSchema) (dots s) s
def get (h : Proof Δ (all s)) (hit : Proof Δ (Travel.slot (dots s) i a)) :
    Proof Δ (valid s a) := by
  rw [← allInst]
  exact (Test.correct _ allFree).take (Entries.get h hit)

def emit (h : Proof Δ (valid s a)) : Proof Δ (Entries.valid (Test.code allSchema) s a) := by
  rw [← allInst] at h
  exact (Test.correct _ allFree).give h

def collect (h : ∀ {P : Formula n} {i : Term n}, Proof (P :: Δ) (inRange (dots s) i) →
    Proof (P :: Δ) (valid s (Env.get (dots s) i))) : Proof Δ (all s) := by
  exact Entries.build (.impIntro (emit (h assumeEq)))

end Picture
end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
