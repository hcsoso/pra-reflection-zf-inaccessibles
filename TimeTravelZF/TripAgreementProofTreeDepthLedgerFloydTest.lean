import TimeTravelZF.TripAgreementProofTreeDepthLedgerTriggerReturn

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

/-- Test the next coordinate, carrying the common bound and the
already chosen coordinates in the parameter. -/
def nest (q : Program 2) : Program 2 :=
  let d := leftCode.apply₁ (.proj 1 : Program 2)
  let u := rightCode.apply₁ (.proj 1 : Program 2)
  let arg := pairCode.apply₂ d (pairCode.apply₂ (.proj 0) u)
  Internal.gate ((Inputs.check q).apply₂ d arg) (.zero 2) (constNat 2 1)

def nestAt (q : Program 2) (d i u : Term n) :
    Tests Δ (Path.binaryArgs i (pair d u)) (nest q)
      (Inputs.passes q d (pair d (pair i u))) := by
  let ys := Path.binaryArgs i (pair d u)
  have a : Proof Δ (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  have b : Proof Δ (.eq (.app (.proj 1) ys) (pair d u)) := .equation (.proj 1 ys)
  have len := Path.Copy.L b
  have arg := binaryComp .pairCode _ _ ys len (binaryComp .pairCode _ _ ys a (Path.Copy.R b))
  have test := binaryComp (Inputs.check q) _ _ ys len arg
  have z : Proof Δ (.eq (.app (.zero 2) ys) .zero) := .equation (.zero ys)
  exact ⟨fun h => gateIntro test z h (oneEq _),fun h => .conjLeft (gateElim test z h)⟩

def link (g i j : Term n) := mem g (pair i j)
def rule (g k a b c : Term n) :=
  Formula.imp (validAt k b) (.imp (link g a b) (.imp (link g b c) (link g a c)))

def schema : Formula 5 := rule (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
def values (g k a b c : Term n) : Fin 5 → Term n :=
  Fin.cases g (Fin.cases k (Fin.cases a (Fin.cases b (Fin.cases c Fin.elim0))))
theorem free : QuantifierFree schema :=
  .imp (.eq _ _) (.imp (.eq _ _) (.imp (.eq _ _) (.eq _ _)))
theorem subst (g k a b c : Term n) :
    schema.subst (values g k a b c) = rule g k a b c := by
  simp only [schema,values,rule,validAt,Internal.lower,link,mem,pair,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst,Fin.cases_zero]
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

end Floyd

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
