import TimeTravelZF.LinkVaultBooks
import TimeTravelZF.BookDispatch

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
variable {driver : Program 4} {R : Formula n}

open Source.Clause (symmClosed congrClosed)

def pending {q : Program 3} : Replace.Branch q → Prop
  | .cut | .clash | .keep .. | .single | .freshKeep | .inserted | .unpack | .split | .inst | .witness | .freshLeaf | .roof | .trans | .edge => False
  | .diagonal | .axiomLeaf .. | .symmetry | .congrEq | .congrMem | .raw | .join => False
  | .insert | .collection => True

def Residual (Δ : List (Formula n)) (driver : Program 4)
    (p i g s x ctx pc w xs a book log refs kids vault : Term n) (R : Formula n) :=
  ∀ {q : Program 3} (br : Replace.Branch q), pending br →
    let Γ := enabled q Replace.scanner x ctx :: Δ
    State Γ driver p i g s x ctx pc w xs a book log refs kids vault →
    Proof Γ (enabled q Replace.scanner x ctx) → Proof Γ R

def remaining (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (rest : Residual Δ driver p i g s x ctx pc w xs a book log refs kids vault R)
    {q : Program 3} (br : Replace.Branch q) (h : pending br) :
    Proof Δ (.imp (enabled q Replace.scanner x ctx) R) :=
  .impIntro (rest br h (old.extend _) (branchAssumption _))

def route (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (step : Next Δ driver p i R)
    (rest : Residual Δ driver p i g s x ctx pc w xs a book log refs kids vault R) :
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

def State.cases (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (step : Next Δ driver p i R)
    (quotes : Library.CheckedCases Δ x ctx R)
    (arith : ArithmeticCases Δ x ctx R)
    (rest : Residual Δ driver p i g s x ctx pc w xs a book log refs kids vault R) : Proof Δ R :=
  Library.casesAt old.live.state.tree arith (route old step rest) (Library.useChecked quotes)

def State.legalStep (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (quotes : Library.CheckedCases Δ x ctx ((source driver).data.legalAt p (.unary .succ i)))
    (arith : ArithmeticCases Δ x ctx ((source driver).data.legalAt p (.unary .succ i)))
    (rest : Residual Δ driver p i g s x ctx pc w xs a book log refs kids vault
      ((source driver).data.legalAt p (.unary .succ i))) :
    Proof Δ ((source driver).data.legalAt p (.unary .succ i)) :=
  old.cases (nextLegal driver p i) quotes arith rest
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
