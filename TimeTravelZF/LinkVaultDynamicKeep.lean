import TimeTravelZF.LinkVaultDynamicBranch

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
namespace Dynamic
open Library.Partial.Walk
variable {src : Bool} {R : Formula n}
open Frozen Frozen.Shadow Correspondence
variable {zs shelf : Term n} {driver : Program 4}
local notation "numeric" => Library.Partial.Walk.code
namespace Dispatch
variable (old : Shadow.Tracked Δ driver p i g s x ctx pc w xs a book log refs kids vault zs shelf)
  (step : Next Δ driver p i R)
include old step
def applyKeep (d : Nat) : Proof Δ (.imp (enabled (Keep.rule d) Replace.scanner x ctx) R) := by
  let F := enabled (Keep.rule d) Replace.scanner x ctx
  have en := branchAssumption (Δ := Δ) F
  have parts := Keep.elim en
  have state := cell (weaken old F) (Proof.conjLeft parts)
  have inc := subsetBridge d (Proof.conjLeft (Proof.conjRight parts))
  exact .impIntro (step (state.restrict inc (Library.promote (.conjRight (.conjRight parts)))))

def applySingle : Proof Δ (.imp (enabled Single.rule Replace.scanner x ctx) R) := by
  let F := enabled Single.rule Replace.scanner x ctx
  have en := branchAssumption (Δ := Δ) F
  have details := Single.elim en
  have state := cell (weaken old F) (Proof.conjLeft details)
  have sub := subCons (memberBridge (Proof.conjLeft (Proof.conjRight details))) (subNil ctx)
  exact .impIntro (step (state.restrict sub (Library.promote (.conjRight (.conjRight details)))))

def applyFreshKeep : Proof Δ (.imp (enabled Fresh.keepRule Replace.scanner x ctx) R) := by
  let F := enabled Fresh.keepRule Replace.scanner x ctx
  let h := argument x
  have en := branchAssumption (Δ := Δ) F
  have details := Fresh.keepElim en
  have eq := Proof.conjLeft (Proof.conjRight details)
  have cellEq : Proof (F :: Δ) (.eq x (unaryCell 1 h ctx (lhs x))) :=
    (Proof.conjLeft details).eqTrans (mapTwo .nodeCode
      (mapTwo .pairCode (.refl .one) (mapTwo .pairCode (.refl (tagTerm 1 h)) eq.symmEq))
      (.refl (pair (lhs x) .zero)))
  have diag : Proof (F :: Δ) (Travel.sub h h) :=
    .conjLeft (diagonalLaw.prove diagonalRules h .zero .zero)
  have inclusion := (mapTwo Lists.included (.refl h) eq).eqTrans
    (Travel.weaken Fresh.bank (Travel.weaken Fresh.banks diag))
  have state := cell (weaken old F) cellEq
  exact .impIntro (step (state.restrict inclusion (Library.promote (.conjRight (.conjRight details)))))

def applyInserted : Proof Δ (.imp (enabled insertedRule Replace.scanner x ctx) R) := by
  let F := enabled insertedRule Replace.scanner x ctx
  have details := insertedElim (branchAssumption (Δ := Δ) F)
  have state := cell (weaken old F) (Proof.conjLeft (Proof.conjRight details))
  let t := tl (tl ctx)
  have diag : Proof (F :: Δ) (Travel.sub t t) :=
    .conjLeft (diagonalLaw.prove diagonalRules t .zero .zero)
  have inclusion : Proof (F :: Δ) (Travel.sub (withoutSecond ctx) ctx) :=
    (mapTwo Lists.included (.refl _) (Proof.conjLeft details)).eqTrans
      (subCons (memHead _ _) (Travel.weaken (hd ctx) (Travel.weaken (hd (tl ctx)) diag)))
  exact .impIntro (step (state.restrict inclusion (Library.promote (.conjRight (.conjRight details)))))


end Dispatch
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
