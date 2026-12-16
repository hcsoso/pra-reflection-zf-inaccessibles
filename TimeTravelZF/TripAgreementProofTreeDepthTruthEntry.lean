import TimeTravelZF.TripAgreementProofTreeDepthTruthGap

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

namespace Truth
open Library.Partial.Walk (code opened)
open Cert.Vault.Correspondence (agreement)

def entry (w f x : Term n) :=
  Formula.conj (holds w f) (.imp (.eq (hd f) (.numeral 11)) (witnessed w f x))

def schema : Formula 3 := entry (.var 0) (.var 1) (.var 2)
def vals (w f x : Term n) : Fin 3 → Term n := Fin.cases w (Fin.cases f (Fin.cases x Fin.elim0))
theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _
theorem inst (w f x : Term n) :
    schema.subst (vals w f x) = entry w f x := by
  simp only [schema,entry,holds,fact,witnessed,body,opened,Library.Partial.Walk.code,Env.nums,Internal.lower,
    lhs,rhs,hd,tl,Formula.subst,Term.subst_binary,Term.subst_unary,Term.numeral,
    Term.subst_zero,Term.subst,vals]
  rfl

def cast (e : Proof Δ (.eq f g)) (u : Proof Δ (.eq x y)) (h : Proof Δ (entry w f x)) :
    Proof Δ (entry w g y) := by
  rw [← inst] at h ⊢
  exact Annotation.transport free (consEq (.refl _) (consEq e (consEq u (fun j => Fin.elim0 j)))) h

def reframe (e : Proof Δ (.eq (Env.nums w) (Env.nums v))) (h : Proof Δ (entry w f x)) :
    Proof Δ (entry v f x) := by
  have link := Cert.Vault.Frozen.codeEq e (Proof.refl f)
  exact .conjIntro (change link (.conjLeft h)) (.impIntro
    (moveBody (PRA.under _ link) (.refl _) (.impElim (PRA.under _ (.conjRight h)) assumeEq)))

def sentWitness (k : Term n) (h : Proof Δ (.eq x (tagTerm 4 (pair (lhs x) (rhs x))))) :
    Proof Δ (.eq (lhs x) (lhs (Cert.sent k x))) := by
  have e := (mapTwo sendCode h (.refl (.unary .succ k))).eqTrans (Cert.Transport.sendNum _ _ _)
  exact ((mapOne .leftCode (mapOne .rightCode (mapOne .pred e))).eqTrans
    (leftField 4 _ _)).symmEq

def receive (old : Proof Δ (valid N p s log y g x c))
    (call : Proof Δ (Track.caller N p s log f q t r v u g w (Env.obj w)))
    (h : Proof Δ (entry w g x)) :
    Proof Δ (entry v f (Cert.sent (origin t) x)) := by
  have comp := Proof.conjLeft (Proof.conjRight call)
  have link := (Proof.conjLeft (Proof.conjRight (Proof.conjRight call))).symmEq
  refine .conjIntro (change link (.conjLeft h)) (.impIntro ?_)
  let A := Formula.eq (hd f) (.numeral 11)
  have tag := (PRA.under A (Proof.conjLeft (Links.weak comp)).symmEq).eqTrans assumeEq
  have num := Proof.conjRight (Proof.conjRight (Proof.conjRight (ProofTree.read old)))
  have shape := Proof.conjLeft (Proof.impElim (PRA.under A num) tag)
  exact moveBody (PRA.under A link) (sentWitness _ shape)
    (.impElim (PRA.under A (.conjRight h)) tag)

def test : Program 2 :=
  (Test.code schema).apply₃ (.proj 1) (leftCode.apply₁ (.proj 0))
    (leftCode.apply₁ (rightCode.apply₁ (.proj 0)))

def testEq (w f x c : Term n) :
    Proof Δ (.eq (.binary test (pair f (pair x c)) w) (.app (Test.code schema) (vals w f x))) := by
  let ts := Path.binaryArgs (pair f (pair x c)) w
  have a : Proof Δ (.eq (.app (.proj 0) ts) (pair f (pair x c))) := .equation (.proj 0 ts)
  exact ternaryComp (Test.code schema) _ _ _ ts (.equation (.proj 1 ts))
    (Path.Copy.L a) (Path.Copy.L (Path.Copy.R a))

def give (h : Proof Δ (entry w f x)) : Proof Δ (Inputs.row test w f x c) := by
  rw [← inst] at h
  exact (testEq _ _ _ _).eqTrans ((Test.correct _ free).give h)
def take (h : Proof Δ (Inputs.row test w f x c)) : Proof Δ (entry w f x) := by
  rw [← inst]
  exact (Test.correct _ free).take ((testEq _ _ _ _).symmEq.eqTrans h)
end Truth
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
