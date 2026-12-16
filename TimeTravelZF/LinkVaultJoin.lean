import TimeTravelZF.LinkVaultSplit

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
variable {driver : Program 4}

def joined (ctx xs kids f h : Term n) :=
  pairTree f h (Exit.get ctx xs f) (Exit.get ctx xs h) (pick ctx kids f) (pick ctx kids h)

def State.split (old : State Δ driver p i g s (TreeScan.terminal f h ctx) ctx pc w xs a book log refs kids vault)
    (left : Proof Δ (mem ctx f)) (right : Proof Δ (mem ctx h))
    (negative : Proof Δ (mem ctx (neg (joinF f h)))) :
    let t := pick ctx a (neg (joinF f h))
    let r := pick ctx refs (neg (joinF f h))
    let c := Transport.tree (keyData t) (Annotation.page t) (origin t) (joined ctx xs kids f h) (sourceF r)
    State Δ driver p (.unary .succ i) (tripMoves g t) (returnsTo s t)
      (Annotation.left t) (push (sourceF r) (context r)) (.unary .succ (counter t))
      (Exit.branch (counter t) (Annotation.frame t))
      (shifted (pairArg ctx xs f h) (origin t) (Annotation.deps t))
      (push (note c) (notes r)) book log (push (pointer c) (children r))
      (push c (Env.get vault (number r))) vault := by
  have run := old.live.state.run
  have key := Annotation.choose run.state.checked.inputs negative
  have link := Links.choose run.active negative
  have pairOk := combine (lookup old.live.certs left) (lookup old.live.certs right)
  have sentOk := Transport.carry (Proof.conjRight (Proof.conjRight key)) pairOk
    (Proof.conjRight (Proof.conjRight link)) (withinSelf _)
  exact old.receive link (readySplit run.state.checked.state key) sentOk
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
