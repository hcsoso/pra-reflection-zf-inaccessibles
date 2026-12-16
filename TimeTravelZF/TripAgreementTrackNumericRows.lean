import TimeTravelZF.TripAgreementTrackNumericLogic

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

namespace Numerical
open ObjectWalk
open Vault.Dynamic (reveal)
open Vault.Dynamic.Project (splitPair)
open Library.Encode Source.Quote

def body (A : F) (σ : Nat → Num)
    (tagged : Proof Δ (.eq (hd (val (form (A.substN σ)))) (.numeral 8)))
    (old : Proof Δ (Joint.valid f (tl (val (form A))) s m q)) :
    Proof Δ (Joint.valid f (tl (val (form (A.substN σ)))) s m q) := by
  have prior := (Proof.conjLeft (Links.weak (Signature.numbers A σ))).eqTrans tagged
  have whole := changeRight (tagShape prior).symmEq (ObjectWalk.Reverse.negate old)
  exact Joint.neg (changeRight (tagShape tagged) (bothTests A σ whole))

def liftOne (a : Term n) (A : F)
    (old : Proof Δ (row testAt (baseAt N p s log y q) (val (form A)) x z)) :
    Proof Δ (row testAt (baseAt N p s log (Env.extended true y a) q)
      (val (form A.liftN)) x z) := by
  have link : Proof Δ (Vault.Correspondence.agreement (Env.extended true y a) y
      (val (form A.liftN)) (val (form A))) :=
    (Library.Partial.Walk.codeEq _ _).eqTrans ((Library.Partial.numberLift y a A).eqTrans
      (Library.Partial.Walk.codeEq _ _).symmEq)
  exact transform (Signature.numbers A nextVar) link.symmEq (fun tagH => body A nextVar tagH) old

def mapContext {test : Program 2} (σ : F → F)
    (step : ∀ (A : F) ⦃X Z : Term n⦄, Proof Δ (row test u (val (form A)) X Z) →
      Proof Δ (row test v (val (form (σ A))) X Z))
    {xs ms : Term n} (Γ : Ctx)
    (old : Proof Δ (aligned test u (val (Library.Encode.env Γ)) xs ms)) :
    Proof Δ (aligned test v (val (Library.Encode.env (Γ.map σ))) xs ms) := by
  match Γ with
  | [] =>
    have e := (mapOne Lists.size (Library.Encode.zero (Δ := Δ))).eqTrans sizeNil
    exact .conjIntro (.conjLeft old) (.conjIntro (.conjLeft (.conjRight old))
      ((mapTwo (Inputs.check (Inputs.inspect test)) e (.refl _)).eqTrans (Inputs.empty _ _)))
  | A :: rest =>
    have eg := Library.Encode.cons (ident (Δ := Δ) (form A)) (ident (Library.Encode.env rest))
    have eh := Library.Encode.cons (ident (Δ := Δ) (form (σ A))) (ident (Library.Encode.env (rest.map σ)))
    have base := Vault.Rows.rewrite eg (.refl _) (.refl _) old
    have ex := Vault.Rows.decompose (Proof.conjLeft base)
    have em := Vault.Rows.decompose (Proof.conjLeft (Proof.conjRight base))
    have parts := Vault.Rows.rewrite (.refl _) ex em base
    have head := step A (Vault.firstRow parts)
    have tail := mapContext σ step rest (Vault.Rows.tail parts)
    exact Vault.Rows.rewrite eh.symmEq ex.symmEq em.symmEq (Inputs.extend tail head)
termination_by structural Γ

def liftAll {Γ : Ctx} (a : Term n) (same : Builds Δ (Library.Encode.env Γ) ctx)
    (old : Proof Δ (allRows N p s log y q ctx xs ann refs ms)) :
    Proof Δ (allRows N p s log (Env.extended true y a) q
      (val (Library.Encode.env (Γ.map F.liftN))) xs ann refs ms) := by
  have X := Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (Proof.conjLeft old)
  have A := Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (Proof.conjLeft (Proof.conjRight old))
  have R := Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (Proof.conjRight (Proof.conjRight old))
  exact .conjIntro (mapContext F.liftN (fun B ⦃_ _⦄ h => liftOne a B h) Γ X)
    (.conjIntro (mapContext F.liftN (fun _ ⦃_ _⦄ h => mirrorIn false _ (mirrorOut h)) Γ A)
      (mapContext F.liftN (fun _ ⦃_ _⦄ h => mirrorIn true _ (mirrorOut h)) Γ R))

def liftAndEnter {Γ : Ctx} (a : Term n) (same : Builds Δ (Library.Encode.env Γ) ctx)
    (old : Proof Δ (allRows N p s log y q ctx xs ann refs ms))
    (head : Proof Δ (condition N p s log (Env.extended true y a) q (hd d)
      x t r m (sourceF r) (Annotation.frame t) (tl d))) :
    Proof Δ (allRows N p s log (Env.extended true y a) q
      (push d (val (Library.Encode.env (Γ.map F.liftN)))) (push x xs) (push t ann) (push r refs)
      (push (packet t r m) ms)) :=
  add (liftAll a same old) head

end Numerical
end Batch
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
