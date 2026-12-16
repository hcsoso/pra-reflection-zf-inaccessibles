import TimeTravelZF.LinkVaultRoof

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

def State.common (old : State Δ driver p i g s (Funding.terminal 17 (pair b d) ctx) ctx pc w xs a book log refs kids vault)
    (negative : Proof Δ (mem ctx (neg (Multi.commonTarget b d)))) :
    let N := (source driver).budget p
    let t := pick ctx a (neg (Multi.commonTarget b d))
    let r := pick ctx refs (neg (Multi.commonTarget b d))
    let c := roofTree r b d (Birth.count s) (origin t)
    State Δ driver p (.unary .succ i) (tripMoves (moveList g s) t) (returnsTo (board N g s) t)
      (Annotation.left t) (push (sourceF r) (context r)) (.unary .succ (counter t))
      (Exit.branch (counter t) (Annotation.frame t))
      (shifted (Multi.commonArg (Birth.count s)) (origin t) (Annotation.deps t))
      (push (note c) (notes r)) book log (push (pointer c) (children r))
      (push c (Env.get vault (number r))) vault := by
  have run := old.live.state.run
  have key := Annotation.choose run.state.checked.inputs negative
  have hit := Links.choose run.active negative
  have pages := Ledger.draw (index s g) .one run.state.pages
  have saved := draw (index s g) .one old.saved
  exact old.receiveAfter pages saved hit (Denials.common run.state.checked.state key)
    (certifyRoof _ _ _ _ _ hit)

def applyCommon (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (step : Next Δ driver p i R) :
    Proof Δ (.imp (enabled (Separate.Leaf.rule 17 Separate.Leaf.roofKeys) Replace.scanner x ctx) R) := by
  let F := enabled (Separate.Leaf.rule 17 Separate.Leaf.roofKeys) Replace.scanner x ctx
  have info := roofFacts (branchAssumption (Δ := Δ) F)
  exact .impIntro (step (((old.extend F).rewrite (Proof.conjLeft info)).common (.conjRight info)))
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
