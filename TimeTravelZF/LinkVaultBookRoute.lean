import TimeTravelZF.LinkVaultNumberIssue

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
open Library
variable {driver : Program 4} {R : Formula n}

def outstanding : Tree → Prop
  | .cut .. | .clash .. | .keep .. | .unpack .. | .split .. | .doubleNeg .. => False
  | .witness .. | .instanceAt .. | .witnessN .. | .instanceN .. => False
  | _ => True

def Interiors (Δ : List (Formula n)) (x ctx : Term n) (R : Formula n) :=
  ∀ (idx : Nat) (path : List Bool), idx < 13 → ∀ z : Library.Site, Reach (startAt idx) path z →
    z.Valid → outstanding z.tree →
    Proof Δ (.imp (.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)) R)

def routeBooks (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (step : Next Δ driver p i R) (more : Interiors Δ x ctx R) :
    Library.CheckedCases Δ x ctx R := by
  rintro idx path lt ⟨t,o,m,Γ⟩ h ok
  cases t
  case cut A u v => exact atCut old step A u v lt h
  case clash A => exact atClash old step A h ok.2
  case keep H u => exact atKeep old step H u lt h ok.2
  case unpack A B u => exact atUnpack old step A B u lt h ok.2
  case split A B u v => exact atSplit old step A B u v h ok
  case witness A u => exact atObjectWitness old step A u lt h ok.2
  case instanceAt A b u => exact atObjectInstance old step A b u h ok
  case witnessN A u => exact atNumberWitness old step A u lt h ok.2
  case instanceN A b u => exact atNumberInstance old step A b u h ok
  case doubleNeg => exact False.elim (by simp [Library.Site.Valid,Normal] at ok)
  all_goals exact more idx path lt _ h ok trivial
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
