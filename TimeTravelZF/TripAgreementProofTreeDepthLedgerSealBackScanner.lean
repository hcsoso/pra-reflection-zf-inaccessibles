import TimeTravelZF.TripAgreementWidthUnary
import TimeTravelZF.TripAgreementDiagonalCompile
import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackEdges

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

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}

namespace Ordinary

/-- Isolate the exact extra premise needed by the replay of a cut. -/
def cutCheck (driver : Program 4) (p s g w x : Term n) :=
  ObjectWalk.Joint.valid (argument x) (argument x) (Exit.dst ((source driver).budget p) s g)
    (Env.obj w) (Env.obj w)

def sourceCheck (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (sc : Proof Δ (fitsAt (size (Env.obj w)) a)) (eq : Proof Δ (.eq (argument x) (rendered a))) :
    Proof Δ (cutCheck driver p s g w x) :=
  (Track.Batch.renderedPresentation sc eq).check (cutBindings _ g old.early)

open ObjectWalk.DiagonalRead (accepts)

def compileSource (sc : Proof Δ (fitsAt d a)) (eq : Proof Δ (.eq f (rendered a))) :
    Proof Δ (accepts d f) :=
  ObjectWalk.DiagonalRead.compile (Track.Batch.renderedPresentation sc eq)

def checkedCut (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (width : Proof Δ (accepts (size (Env.obj w)) (argument x))) :
    Proof Δ (cutCheck driver p s g w x) :=
  ObjectWalk.DiagonalRead.useWidth (cutBindings _ g old.early) width

def pending {q : Program 3} : Replace.Branch q → Prop
  | .freshLeaf | .roof | .edge | .trans | .cut | .clash | .split | .unpack | .keep .. | .single | .inserted | .freshKeep => False
  | _ => True

def Remaining (Δ : List (Formula n)) (x ctx : Term n) (R : Formula n) :=
  ∀ {q : Program 3} (br : Replace.Branch q), pending br →
    Proof Δ (.imp (enabled q Replace.scanner x ctx) R)

def scanStep (ih : Successors Δ driver p i R)
    {Θ : List (Formula n)} (e : Embedding Δ Θ)
    (old : Running Θ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (clr : Proof Θ (Clear.state s log))
    (check : Proof Θ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (width : Proof Θ (WidthScan.valid x (size (Env.obj w))))
    (arith : Links.ArithmeticCases Θ x ctx R)
    (rest : Remaining Θ x ctx R) : Proof Θ (.imp (provesAt Replace.scanner x ctx) R) := by
  suffices steps : Replace.BranchProofs Replace.scanner Θ x ctx R from
    .impIntro (Replace.casesAt (.logical (.premise .zero))
      (fun a h v => PRA.under _ (arith a h v)) (fun b => PRA.under _ (steps b)))
  have down : ∀ {F : Formula n}, Full.Next (F :: Θ) driver replayGate p i R :=
    fun {_} => ih.next (.skip _ e)
  have resume : ∀ {F G : Formula n}, Full.Next (G :: F :: Θ) driver replayGate p i R :=
    fun {_ _} => ih.next (.skip _ (.skip _ e))
  have special : ∀ {F G : Formula n}, Full.Handler (G :: F :: Θ) driver replayGate p i R :=
    fun {_ _} => ih.special (.skip _ (.skip _ e))
  intro q br
  have other := rest br
  cases br
  case cut =>
    let F := enabled cutRule Replace.scanner x ctx
    have en := branchAssumption (Δ := Θ) F
    have info := cutElim (rule := Replace.scanner) (x := x) (g := ctx) (.conjLeft en) (.conjRight en)
    have kids := Proof.conjRight info
    have pass := WidthScan.atCut (PRA.under F width) en
    have sizes := Proof.conjRight pass
    exact .impIntro (Full.cut (PRA.under F clr) ((old.weaken F).change (.conjLeft info))
      (PRA.under F check) (Depth.ordinary w (.conjLeft kids) (.conjLeft sizes))
      (Depth.ordinary w (.conjRight kids) (.conjRight sizes))
      (checkedCut (old.weaken F) (.conjLeft pass)) down)
  case freshLeaf => exact applyFreshLeaf (.conjRight clr) old check resume special
  case roof => exact applyRoof (.conjRight clr) old check resume special
  case edge => exact applyEdge (.conjRight clr) old check resume special
  case trans => exact applyTrans (.conjRight clr) old check resume special
  case clash => exact applyClash (.conjRight clr) old check resume special
  case split => exact applySplit (.conjRight clr) old check resume special
  case unpack => exact applyUnpack clr old check down width
  case keep d _ _ => exact applyKeep clr old check down width d
  case single => exact applySingle clr old check down width
  case inserted => exact applyInserted clr old check down width
  case freshKeep => exact applyFreshKeep clr old check down width
  all_goals exact other trivial

end Ordinary

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
