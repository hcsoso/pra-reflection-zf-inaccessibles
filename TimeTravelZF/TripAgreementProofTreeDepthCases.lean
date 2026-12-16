import TimeTravelZF.TripAgreementProofTreeDepthUnary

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

/-- The zero branch keeps the very history row that was selected by the
denial. Its gate checks the original saved frame and the full target. -/
structure SpecialReturn (Δ : List (Formula n)) (driver : Program 4) (gate : Program 1)
    (p i g s log stack trees t r arg out : Term n) where
  back : Store.Landing Δ driver gate p i g s log stack trees t r arg out
  zero : Proof Δ (.eq (Annotation.left t) .zero)
  guard : Proof Δ (Mixed.guarded gate (Annotation.frame t) (Links.target t r))
  sites : Proof Δ (Depth.sites gate log)
  past : Proof Δ (origins log)

def Proceed (Δ : List (Formula n)) (driver : Program 4) (gate : Program 1) (p i : Term n) (R : Formula n) :=
  ∀ {g s x ctx pc w xs log stack trees ann refs ms cs : Term n},
    Running Δ driver gate p (.unary .succ i) g s x ctx pc w xs log stack trees ann refs ms cs →
    Proof Δ R

def Trigger (Δ : List (Formula n)) (driver : Program 4) (gate : Program 1) (p i : Term n) (R : Formula n) :=
  ∀ {g s log stack trees t r arg out : Term n},
    SpecialReturn Δ driver gate p i g s log stack trees t r arg out → Proof Δ R

def Arrival.resolve (old : Arrival Δ driver gate p i g s log stack trees ctx ann refs cs f a c)
    (step : ∀ {F : Formula n}, Proceed (F :: Δ) driver gate p i R)
    (special : ∀ {F : Formula n}, Trigger (F :: Δ) driver gate p i R) : Proof Δ R := by
  let l := Annotation.left (pick ctx ann (neg f))
  refine casesOf (P := .eq l .zero) (Q := nonzeroTerm l) (.impIntro (branchAssumption _)) ?_
    (step old.ordinary)
  exact special ⟨liftLanding _ old.back,assumeEq,
    .impElim (PRA.under _ (.conjLeft old.back.site)) assumeEq,
    PRA.under _ old.sites,PRA.under _ old.past⟩

def proceedLegal (driver : Program 4) (gate : Program 1) (p i : Term n) :
    Proceed Δ driver gate p i ((source driver).data.legalAt p (.unary .succ i)) :=
  fun state => state.run.site.sync.legal

def triggerLegal (driver : Program 4) (gate : Program 1) (p i : Term n) :
    Trigger Δ driver gate p i ((source driver).data.legalAt p (.unary .succ i)) :=
  fun state => state.back.run.legal
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
