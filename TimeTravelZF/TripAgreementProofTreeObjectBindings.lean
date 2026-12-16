import TimeTravelZF.TripAgreementProofTreeObjectLogic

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
namespace ObjectLift
open Library.Encode Source.Quote
open ObjectWalk Occurrence
variable {σ τ : Nat → Nat}
open Track.Batch (changeBody changeRight baseAt)
open Cert.Vault.Correspondence (agreement)
open Joint (mask maskPush)
open NumericLift (rebuild terminal castHead castLink pairEq)

/-- The second equality is essential for instantiation. An absent
slot and a slot containing zero have the same ordinary reading. -/
structure Bindings (Δ : List (Formula n)) (σ τ : Nat → Nat) (y v : Term n) where
  actual : Reads Δ σ τ (Env.obj y) (Env.obj v)
  marked : Reads Δ σ τ (mask (Env.obj y)) (mask (Env.obj v))

def Bindings.under (h : Bindings Δ σ τ y v) (P : Formula n) : Bindings (P :: Δ) σ τ y v :=
  ⟨fun i => PRA.under P (h.actual i),fun i => PRA.under P (h.marked i)⟩

def Bindings.obj (h : Bindings Δ σ τ y v) (t : Term n) :
    Bindings Δ (ZF.up σ) (ZF.up τ) (Env.extended false y t) (Env.extended false v t) := by
  have a := Proof.conjLeft (Env.extendEq (Δ := Δ) false y t)
  have b := Proof.conjLeft (Env.extendEq (Δ := Δ) false v t)
  exact ⟨rewriteReads a b (extend t h.actual),
    rewriteReads ((mapTwo (Lists.transform (.proj 1)) a (.refl .one)).eqTrans (maskPush _ _))
      ((mapTwo (Lists.transform (.proj 1)) b (.refl .one)).eqTrans (maskPush _ _))
      (extend .one h.marked)⟩

def Bindings.num (h : Bindings Δ σ τ y v) (t : Term n) :
    Bindings Δ σ τ (Env.extended true y t) (Env.extended true v t) := by
  have a := Proof.conjLeft (Env.extendEq (Δ := Δ) true y t)
  have b := Proof.conjLeft (Env.extendEq (Δ := Δ) true v t)
  exact ⟨rewriteReads a b h.actual,
    rewriteReads (mapTwo (Lists.transform (.proj 1)) a (.refl .one))
      (mapTwo (Lists.transform (.proj 1)) b (.refl .one)) h.marked⟩

def both (A : F) (h : Bindings Δ σ τ y v)
    (old : Proof Δ (Joint.valid f (val (form (A.rename σ))) s m (Env.obj y))) :
    Proof Δ (Joint.valid f (val (form (A.rename τ))) s m (Env.obj v)) :=
  .conjIntro (renameProof A σ τ (initial f s m h.actual)
    (withinSelf _) (withinSelf _) (withinSelf _) (.conjLeft old))
    (renameProof A σ τ (initial f Joint.probe (mask m) h.marked)
      (withinSelf _) (withinSelf _) (withinSelf _) (.conjRight old))

def atomic (A : F) (h : Bindings Δ σ τ y v)
    (link : Proof Δ (agreement y v (val (form (A.rename σ))) (val (form (A.rename τ)))))
    (old : Proof Δ (valid N p s log y (val (form (A.rename σ))) x c))
    (small : Proof Δ (Cert.terminalTag (val (form (A.rename τ))))) :
    let g := val (form (A.rename τ))
    Proof Δ (valid N p s log v g x (node (header g x v (pointer c)) .zero .zero)) := by
  let P : Formula n := Formula.eq (hd (val (form (A.rename τ)))) (.numeral 8)
  have same := Links.join (Signature.reverse (Signature.objects (Δ := Δ) A σ)) (Signature.objects A τ)
  have tag : Proof (P :: Δ) P := assumeEq
  have before := (PRA.under P (Proof.conjLeft (Links.weak same))).eqTrans tag
  have prior := Proof.impElim (PRA.under P (Track.Batch.take (ProofTree.active old))) before
  have body := Proof.conjRight (Proof.conjRight (Proof.conjRight prior))
  have whole := changeRight (tagShape before).symmEq (ObjectWalk.Reverse.negate body)
  have moved := Joint.neg (changeRight (tagShape tag) (both A (h.under P) whole))
  exact leaf (Track.Batch.give (.impIntro (changeBody (PRA.under P same) (PRA.under P link)
    tag prior moved))) small
end ObjectLift
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
