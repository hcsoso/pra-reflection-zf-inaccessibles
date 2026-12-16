import TimeTravelZF.TripAgreementProofTreeDepthArchive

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

open Exit (neg)
open Inputs (pick)
variable {gate : Program 1}

/-- The selected physical row and the depth check must be read at
the same immutable history index, even after a copy. -/
def onReturn (safe : Proof Δ (sites gate log))
    (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (denied : Proof Δ (mem ctx (neg f))) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    Proof Δ (.imp (nonzeroTerm (Annotation.left t))
      (ready (Annotation.left t) (push (sourceF r) (Links.context r)) (Mixed.frameFor t))) := by
  have call := Track.Batch.selectedCall (Proof.conjRight (Proof.conjLeft old)) denied
  have ptr := Proof.conjLeft (Track.useCaller (Track.fromPending call))
  exact .impIntro (fetch (PRA.under _ safe) (PRA.under _ ptr) (branchAssumption _))

def rootChecked (j : Nat) (lt : j < 13) (entry : Stock.Entry)
    (same : book j = entry) (ok : Proof Δ (.eq (TreeScan.ctx
      (.binary (Source.Quote.addr entry.tree entry.ctx) .zero .zero)) g))
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral (widthAt j)))) :
    Proof Δ (ready (lowered (.binary (Source.Quote.addr entry.tree entry.ctx) .zero .zero)) g w) := by
  subst entry
  exact atKey ((listed j []).mpr ⟨lt,rootPath _⟩) (.refl _)
    ((lowerContext _).eqTrans ok) bound

def closedRoot {A : F} (w : Term n) (d : Source.Closed A) (j : Nat) (lt : j < 13)
    (same : book j = Library.closed d) (zero : widthAt j = 0) :
    Proof Δ (ready (lowered (ClosedUse.raw d)) (push (ClosedUse.form A) .zero) w) := by
  refine rootChecked j lt (Library.closed d) same (ClosedUse.rawCtx d) ?_
  rw [zero]
  exact fitOfGap (zeroAdd _)

def savedRoot (entry : Replace.Saved) (j : Nat) (lt : j < 13) (same : book j = Library.saved entry)
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral (widthAt j)))) :
    Proof Δ (ready (lowered (.binary entry.address .zero .zero)) (.binary entry.context .zero .zero) w) :=
  rootChecked j lt (Library.saved entry) same (Stock.addressContext _ _ _ _) bound
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
