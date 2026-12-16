import TimeTravelZF.LinkVaultReopen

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

def pending {q : Program 3} : Replace.Branch q → Prop
  | .cut | .clash | .keep .. | .single | .freshKeep | .inserted | .unpack | .split | .inst | .witness => False
  | _ => True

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
    (witness : Proof Δ (.imp (enabled witnessRule Replace.scanner x ctx) R))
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
  | .witness => exact witness
  | .freshKeep => exact applyFreshKeep old step
  | .freshLeaf => exact remaining old rest .freshLeaf trivial
  | .inst => exact applyInstance old step
  | .diagonal => exact remaining old rest .diagonal trivial
  | .axiomLeaf j lt => exact remaining old rest (.axiomLeaf j lt) trivial
  | .symmetry => exact remaining old rest .symmetry trivial
  | .congrEq => exact remaining old rest .congrEq trivial
  | .congrMem => exact remaining old rest .congrMem trivial
  | .trans => exact remaining old rest .trans trivial
  | .edge => exact remaining old rest .edge trivial
  | .roof => exact remaining old rest .roof trivial
  | .insert => exact remaining old rest .insert trivial
  | .collection => exact remaining old rest .collection trivial
  | .raw => exact remaining old rest .raw trivial
  | .join => exact remaining old rest .join trivial

def State.cases (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (step : Next Δ driver p i R)
    (witness : Proof Δ (.imp (enabled witnessRule Replace.scanner x ctx) R))
    (arith : ArithmeticCases Δ x ctx R)
    (rest : Residual Δ driver p i g s x ctx pc w xs a book log refs kids vault R) : Proof Δ R :=
  Replace.casesAt old.live.state.tree arith (route old step witness rest)

def State.legalStep (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (arith : ArithmeticCases Δ x ctx ((source driver).data.legalAt p (.unary .succ i)))
    (rest : Residual Δ driver p i g s x ctx pc w xs a book log refs kids vault
      ((source driver).data.legalAt p (.unary .succ i))) :
    Proof Δ ((source driver).data.legalAt p (.unary .succ i)) :=
  old.cases (nextLegal driver p i) old.witnessLegal arith rest
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
