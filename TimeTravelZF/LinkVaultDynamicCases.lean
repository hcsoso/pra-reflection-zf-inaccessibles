import TimeTravelZF.LinkVaultDynamicCatalogue

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Dynamic.Dispatch
open Frozen
variable {zs shelf : Term n} {driver : Program 4} {R : Formula n}
open Source.Clause (symmClosed congrClosed)

def Residual (Δ : List (Formula n)) (driver : Program 4)
    (p i g s x ctx pc w xs a book log refs kids vault zs shelf : Term n) (R : Formula n) :=
  ∀ {q : Program 3} (br : Replace.Branch q), pending br →
    let Γ := enabled q Replace.scanner x ctx :: Δ
    Shadow.Tracked Γ driver p i g s x ctx pc w xs a book log refs kids vault zs shelf →
    Proof Γ (enabled q Replace.scanner x ctx) → Proof Γ R

def remaining (old : Shadow.Tracked Δ driver p i g s x ctx pc w xs a book log refs kids vault zs shelf)
    (rest : Residual Δ driver p i g s x ctx pc w xs a book log refs kids vault zs shelf R)
    {q : Program 3} (br : Replace.Branch q) (h : pending br) :
    Proof Δ (.imp (enabled q Replace.scanner x ctx) R) :=
  .impIntro (rest br h (weaken old _) (branchAssumption _))

def route (old : Shadow.Tracked Δ driver p i g s x ctx pc w xs a book log refs kids vault zs shelf)
    (step : Next Δ driver p i R)
    (rest : Residual Δ driver p i g s x ctx pc w xs a book log refs kids vault zs shelf R) :
    Replace.BranchProofs Replace.scanner Δ x ctx R := by
  intro q br
  match br with
  | .cut => exact applyCut old step
  | .clash => exact applyClash old step
  | .single => exact applySingle old step
  | .keep d _ _ => exact applyKeep old step d
  | .unpack => exact applyUnpack old step
  | .split => exact applySplit old step
  | .inserted => exact applyInserted old step
  | .witness => exact applyWitness old step
  | .freshKeep => exact applyFreshKeep old step
  | .freshLeaf => exact applyBank old step
  | .inst => exact applyInstance old step
  | .diagonal => exact applyClosed old step Source.diagonalLeaf 0 (by decide) rfl
  | .axiomLeaf j lt => exact applyClosed old step (Ax.leaf j) (j+6) (by omega) rfl
  | .symmetry => exact applyClosed old step symmClosed 1 (by decide) rfl
  | .congrEq => exact applyClosed old step (congrClosed .eq) 2 (by decide) rfl
  | .congrMem => exact applyClosed old step (congrClosed .mem) 3 (by decide) rfl
  | .trans => exact applyTrans old step
  | .edge => exact applyEdge old step
  | .roof => exact applyCommon old step
  | .insert => exact remaining old rest .insert trivial
  | .collection => exact remaining old rest .collection trivial
  | .raw => exact applySaved old step Replace.rawBook 4 (by decide) rfl
  | .join => exact applySaved old step Replace.joinBook 5 (by decide) rfl

def casesAt (old : Shadow.Tracked Δ driver p i g s x ctx pc w xs a book log refs kids vault zs shelf)
    (step : Next Δ driver p i R)
    (quotes : Interiors Δ x ctx R)
    (arith : ArithmeticCases Δ x ctx R)
    (rest : Residual Δ driver p i g s x ctx pc w xs a book log refs kids vault zs shelf R) : Proof Δ R :=
  Library.casesAt old.current.guarded.state.live.state.tree arith (route old step rest) (Library.useChecked (routeBooks old step quotes))

def legalStep (old : Shadow.Tracked Δ driver p i g s x ctx pc w xs a book log refs kids vault zs shelf)
    (quotes : Interiors Δ x ctx ((source driver).data.legalAt p (.unary .succ i)))
    (arith : ArithmeticCases Δ x ctx ((source driver).data.legalAt p (.unary .succ i)))
    (rest : Residual Δ driver p i g s x ctx pc w xs a book log refs kids vault zs shelf
      ((source driver).data.legalAt p (.unary .succ i))) :
    Proof Δ ((source driver).data.legalAt p (.unary .succ i)) :=
  casesAt old (legal driver p i) quotes arith rest
end Dynamic.Dispatch
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
