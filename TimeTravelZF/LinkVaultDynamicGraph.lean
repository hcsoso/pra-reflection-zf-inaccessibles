import TimeTravelZF.LinkVaultDynamicRoof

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
variable {op q : Nat}
def graph (old : Shadow.Tracked Δ driver p i g s (Funding.terminal op b ctx) ctx pc w xs a book log refs kids vault zs shelf)
    (lo : 10 ≤ op) (hi : op < 17) (lt : q < 5)
    (req : Proof Δ (supplies graphArgs op b ctx w xs (tagTerm q f) arg))
    (negative : Proof Δ (mem ctx (neg (tagTerm q f)))) :
    let t := pick ctx a (neg (tagTerm q f))
    let r := pick ctx refs (neg (tagTerm q f))
    let c := atomTree (sourceF r) (sent (origin t) arg)
    Shadow.Tracked Δ driver p (.unary .succ i) (tripMoves g t) (returnsTo s t)
      (Annotation.left t) (push (sourceF r) (context r)) (.unary .succ (counter t))
      (Exit.branch (counter t) (Annotation.frame t))
      (shifted arg (origin t) (Annotation.deps t))
      (push (note c) (notes r)) book log (push (pointer c) (children r))
      (push c (Env.get vault (Links.number r))) vault (push (atomMark q) (Env.get shelf (Links.number r))) shelf := by

  let t := pick ctx a (neg (tagTerm q f))
  have base := old.current.guarded
  have back := Frozen.access base.ok base.archive base.state.live.state.run.active negative
  have hit := Proof.conjLeft back
  have same := Proof.conjRight (Proof.conjRight hit)
  have tag := (Proof.conjLeft (weak same)).symmEq.eqTrans (headEq _ _)
  have data := markAtom lt tag (sent (origin t) arg)
  have eq := (lowCode q lt w f).symmEq.eqTrans (Proof.conjRight (Proof.conjRight back))
  have st := base.state.graph lo hi (by omega) (by omega) (by omega) (by omega) req negative
  exact ⟨⟨⟨st, Frozen.insert (j := q) (by omega) (by omega)
    tag (.conjLeft (.conjRight back)) _ _, base.archive⟩,
    Shadow.add (Storage.fetch old.history hit) (Shadow.change eq data)⟩,old.history⟩

namespace Dispatch
open Separate.Leaf (transKeys edgeKeys)
def applyTrans (old : Shadow.Tracked Δ driver p i g s x ctx pc w xs a book log refs kids vault zs shelf)
    (step : Next Δ driver p i R) :
    Proof Δ (.imp (enabled (Separate.Leaf.rule 10 transKeys) Replace.scanner x ctx) R) := by
  let F := enabled (Separate.Leaf.rule 10 transKeys) Replace.scanner x ctx
  have info := transFacts (branchAssumption (Δ := Δ) F)
  have st := cell (weaken old F) (Proof.conjLeft info)
  exact .impIntro (step (Dynamic.graph st (q := 2) (by decide) (by decide) (by decide)
    (transArgs _ _ _ _) (.conjRight (.conjRight (.conjRight info)))))

def applyEdge (old : Shadow.Tracked Δ driver p i g s x ctx pc w xs a book log refs kids vault zs shelf)
    (step : Next Δ driver p i R) :
    Proof Δ (.imp (enabled (Separate.Leaf.rule 11 edgeKeys) Replace.scanner x ctx) R) := by
  let F := enabled (Separate.Leaf.rule 11 edgeKeys) Replace.scanner x ctx
  have info := edgeFacts (branchAssumption (Δ := Δ) F)
  have st := cell (weaken old F) (Proof.conjLeft info)
  exact .impIntro (step (Dynamic.graph st (q := 2) (by decide) (by decide) (by decide)
    (edgeArgs _ _ _ _) (.conjRight (.conjRight info))))

end Dispatch
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
