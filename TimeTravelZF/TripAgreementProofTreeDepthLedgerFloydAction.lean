import TimeTravelZF.TripAgreementProofTreeDepthLedgerFloydArrows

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

namespace Floyd

namespace Action
/-- The two implications change the source and target respectively.
The same equality edge is used in its original orientation. -/
def rule (g k a b c : Term n) :=
  Formula.imp (link g a b) (.conj (.imp (link k b c) (link k a c))
    (.imp (link k c a) (link k c b)))

def schema : Formula 5 := rule (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
def values (g k a b c : Term n) : Fin 5 → Term n :=
  Fin.cases g (Fin.cases k (Fin.cases a (Fin.cases b (Fin.cases c Fin.elim0))))
theorem free : QuantifierFree schema :=
  .imp (.eq _ _) (.conj (.imp (.eq _ _) (.eq _ _)) (.imp (.eq _ _) (.eq _ _)))
theorem subst (g k a b c : Term n) :
    schema.subst (values g k a b c) = rule g k a b c := by
  simp only [schema,values,rule,link,mem,pair,Formula.subst,
    Term.subst_binary,Term.subst_one,Term.subst,Fin.cases_zero]
  all_goals rfl

def fields : Arguments 2 5 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let u := R (.proj 1)
  let v := R u
  let t := R v
  .cons (L t) (.cons (R t) (.cons (L v) (.cons (L u) (.cons (.proj 0) .nil))))

def test : Program 2 := .comp (Test.code schema) fields
def valid (d g k : Term n) := Inputs.passes (nest (nest test)) d (pair d (pair g k))

def equation (d g k a b c : Term n) :
    Proof Δ (.eq (.binary test c (pair d (pair b (pair a (pair g k)))))
      (.app (Test.code schema) (values g k a b c))) := by
  let z := pair d (pair b (pair a (pair g k)))
  let ys := Path.binaryArgs c z
  have p : Proof Δ (.eq (.app (.proj 1) ys) z) := .equation (.proj 1 ys)
  have u := Path.Copy.R p
  have v := Path.Copy.R u
  have t := Path.Copy.R v
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ys fields)
    (ys := values g k a b c) (.equation (.comp _ fields ys)) ?_
  exact consEq (Path.Copy.L t) (consEq (Path.Copy.R t) (consEq (Path.Copy.L v)
    (consEq (Path.Copy.L u) (consEq (.equation (.proj 0 ys)) (fun i => Fin.elim0 i)))))
def read (ok : Proof Δ (valid d g k)) (l : Proof Δ (validAt d a))
    (m : Proof Δ (validAt d b)) (r : Proof Δ (validAt d c)) : Proof Δ (rule g k a b c) := by
  have left := (nestAt _ _ _ _).elim (Inputs.read ok l)
  have mid := (nestAt _ _ _ _).elim (Inputs.read left m)
  rw [← subst]
  exact (Test.correct _ free).take ((equation _ _ _ _ _ _).symmEq.eqTrans (Inputs.read mid r))

def give (d : Term n) (h : Proof Δ (rule g k a b c)) :
    Proof Δ (Inputs.ok test c (pair d (pair b (pair a (pair g k))))) := by
  rw [← subst] at h
  exact (equation _ _ _ _ _ _).eqTrans ((Test.correct _ free).give h)

def build (h : ∀ {P Q R : Formula n} {a b c : Term n},
    Proof (R :: Q :: P :: Δ) (validAt d a) → Proof (R :: Q :: P :: Δ) (validAt d b) →
    Proof (R :: Q :: P :: Δ) (validAt d c) → Proof (R :: Q :: P :: Δ) (rule g k a b c)) :
    Proof Δ (valid d g k) := by
  refine Inputs.certify (.impIntro ((nestAt _ _ _ _).intro ?_))
  refine Inputs.certify (.impIntro ((nestAt _ _ _ _).intro ?_))
  refine Inputs.certify (.impIntro (give d ?_))
  exact h (PRA.under _ (PRA.under _ assumeEq)) (PRA.under _ assumeEq) assumeEq


def reflexive (g : Term n) (h : Proof Δ (validAt d i)) : Proof Δ (link (eqPart d g) i i) :=
  changeMem (Grid.closeEq _ _) (Grid.through h h (Grid.edge h h (Grid.diagonal _ _)) d)

def initial (d g h : Term n) : Proof Δ (valid d (eqPart d g) (arrows d (eqPart d g) h)) := by
  refine build ?_
  intro P Q R a b c l m r
  let E := link (eqPart d g) a b
  have e := branchAssumption (Δ := R :: Q :: P :: Δ) E
  have refl := reflexive g r
  exact .impIntro (.conjIntro
    (.impIntro (reattach (PRA.under _ (PRA.under _ l)) (PRA.under _ (PRA.under _ r))
      (PRA.under _ e) (PRA.under _ (PRA.under _ refl)) assumeEq))
    (.impIntro (reattach (PRA.under _ (PRA.under _ r)) (PRA.under _ (PRA.under _ m))
      (PRA.under _ (PRA.under _ refl)) (PRA.under _ e) assumeEq)))

def change (e : Proof Δ (.eq h x)) (old : Proof Δ (valid d g x)) : Proof Δ (valid d g h) :=
  (mapTwo (Inputs.check (nest (nest test))) (.refl d)
    (mapTwo .pairCode (.refl d) (mapTwo .pairCode (.refl g) e))).eqTrans old

end Action

end Floyd

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
