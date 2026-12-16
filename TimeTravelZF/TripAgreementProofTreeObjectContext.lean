import TimeTravelZF.TripAgreementProofTreeObjectLift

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

open Track.Batch
variable {ctx xs cs ms stack trees ann refs : Term n}

def activeRows (active : Proof Δ (Context.checks N p s log y ctx xs cs))
    (link : Proof Δ (Context.linked ctx cs ms)) :
    Proof Δ (aligned testAt (baseAt N p s log y (Env.obj y)) ctx xs ms) := by
  refine Inputs.build (.conjLeft active) (.conjLeft (.conjRight link)) (.impIntro ?_)
  let slot := witness (Inputs.inspect testAt) (size ctx) (Inputs.bundle (baseAt N p s log y (Env.obj y)) ctx xs ms)
  let P := inRange ctx slot
  have head := Context.take (Inputs.atRow (i := slot) (PRA.under P active) assumeEq)
  have eq := Context.mirrorRead (Inputs.atRow (i := slot) (PRA.under P link) assumeEq)
  exact Inputs.change (.refl _) (.refl _) ((Reframe.samePacket y (Proof.conjLeft head)).eqTrans eq)
    (ProofTree.active (Reframe.exactFrame head))

def lifted (y a xs cs : Term n) :=
  NumericLift.mappedTrees F.lift y (Env.extended false y a) xs cs

def atObject {Γ : Ctx} (a : Term n) (same : Builds Δ (Library.Encode.env Γ) ctx)
    (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs)) :
    Proof Δ (Store.state N p s log stack trees (Env.extended false y a)
      (val (Library.Encode.env (Γ.map F.lift))) xs ann refs ms (lifted y a xs cs Γ)) := by
  have data := NumericLift.mapRows F.lift (Env.extended false y a) (fun A ⦃_ _⦄ h => liftOne a A h) Γ
    (Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (Store.current old))
    (Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (Proof.conjRight (Proof.conjRight (Proof.conjRight old))))
  have rows := Proof.conjRight (Proof.conjRight (Proof.conjLeft old))
  have notes := Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (Proof.conjLeft rows)
  have refs := Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (Proof.conjRight rows)
  exact .conjIntro (.conjIntro (.conjLeft (.conjLeft old))
    (.conjIntro (activeRows (.conjLeft data) (.conjRight data))
      (.conjIntro
        (Numerical.mapContext F.lift (fun _ ⦃_ _⦄ h => mirrorIn false _ (mirrorOut h)) Γ notes)
        (Numerical.mapContext F.lift (fun _ ⦃_ _⦄ h => mirrorIn true _ (mirrorOut h)) Γ refs))))
    (.conjIntro (.conjLeft (.conjRight old)) data)
end ObjectLift
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
