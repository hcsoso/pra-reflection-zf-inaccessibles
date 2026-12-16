import TimeTravelZF.LinkVaultDynamicWitness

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
def Next (Δ : List (Formula n)) (driver : Program 4) (p i : Term n) (R : Formula n) :=
  ∀ {F : Formula n} {g s x ctx pc w xs a book log refs kids vault zs shelf : Term n},
    Shadow.Tracked (F :: Δ) driver p (.unary .succ i) g s x ctx pc w xs a book log refs kids vault zs shelf →
    Proof (F :: Δ) R

def legal (driver : Program 4) (p i : Term n) :
    Next Δ driver p i ((source driver).data.legalAt p (.unary .succ i)) :=
  fun v => v.current.guarded.state.live.state.run.state.checked.state.site.sync.legal

variable (old : Shadow.Tracked Δ driver p i g s x ctx pc w xs a book log refs kids vault zs shelf)
include old
def weaken (F : Formula n) :
    Shadow.Tracked (F :: Δ) driver p i g s x ctx pc w xs a book log refs kids vault zs shelf :=
  ⟨⟨⟨old.current.guarded.state.extend F, PRA.under _ old.current.guarded.ok,
    PRA.under _ old.current.guarded.archive⟩, PRA.under _ old.current.labels⟩, PRA.under _ old.history⟩

def cell (e : Proof Δ (.eq x y)) :
    Shadow.Tracked Δ driver p i g s y ctx pc w xs a book log refs kids vault zs shelf :=
  ⟨⟨⟨old.current.guarded.state.rewrite e, old.current.guarded.ok, old.current.guarded.archive⟩,
    old.current.labels⟩, old.history⟩

variable (step : Next Δ driver p i R)
include step

def applyCut : Proof Δ (.imp (enabled cutRule Replace.scanner x ctx) R) := by
  let F := enabled cutRule Replace.scanner x ctx
  have en := branchAssumption (Δ := Δ) F
  have info := cutElim (rule := Replace.scanner) (x := x) (g := ctx) (.conjLeft en) (.conjRight en)
  have st := cell (weaken old F) (Proof.conjLeft info)
  have out := Proof.conjRight info
  exact .impIntro (step (Dynamic.quotedCut st (Library.promote (.conjLeft out))
    (Library.promote (.conjRight out))))

def applyClash : Proof Δ (.imp (enabled clashRule Replace.scanner x ctx) R) := by
  let F := enabled clashRule Replace.scanner x ctx
  have en := branchAssumption (Δ := Δ) F
  have eq := Proof.conjLeft (clashElim en)
  exact .impIntro (step (Dynamic.clash (cell (weaken old F) eq) (rewriteEnabled eq en)))

def applyUnpack : Proof Δ (.imp (enabled unpackRule Replace.scanner x ctx) R) := by
  let F := enabled unpackRule Replace.scanner x ctx
  have info := unpackElim (branchAssumption (Δ := Δ) F)
  have st := cell (weaken old F) (Proof.conjLeft info)
  have out := Proof.conjRight info
  exact .impIntro (step (Dynamic.quotedUnpack st (memberBridge (.conjLeft out))
    (Library.promote (.conjRight out))))

def applySplit : Proof Δ (.imp (enabled splitRule Replace.scanner x ctx) R) := by
  let F := enabled splitRule Replace.scanner x ctx
  have info := terminalElim (branchAssumption (Δ := Δ) F)
  have state := cell (weaken old F) (Proof.conjLeft info)
  have head := Proof.conjRight info
  have rest := Proof.conjRight head
  exact .impIntro (step (Dynamic.returnPair state (memberBridge (.conjLeft head))
    (memberBridge (.conjLeft rest)) (memberBridge (.conjRight rest))))

def applyWitness : Proof Δ (.imp (enabled witnessRule Replace.scanner x ctx) R) :=
  .impIntro (step (Dynamic.witness (weaken old _) (branchAssumption _)))

def applyInstance : Proof Δ (.imp (enabled Inst.rule Replace.scanner x ctx) R) := by
  let F := enabled Inst.rule Replace.scanner x ctx
  have info := instFacts (branchAssumption (Δ := Δ) F)
  have st := cell (weaken old F) (Proof.conjLeft info)
  have out := Proof.conjRight info
  exact .impIntro (step (Dynamic.applyObject st (.conjLeft out) (.conjLeft (.conjRight out))
    (.conjRight (.conjRight out))))
end Dispatch
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
