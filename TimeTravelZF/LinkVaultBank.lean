import TimeTravelZF.LinkVaultDrawReturn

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

def bankFacts (en : Proof Δ (enabled Fresh.leafRule Replace.scanner x ctx)) :
    Proof Δ (.conj (.eq x (Funding.terminal 21 .zero ctx)) (mem ctx (neg Fresh.banks))) := by
  have info := Fresh.leafElim en
  have eq := Proof.conjRight info
  exact .conjIntro ((Proof.conjLeft info).eqTrans
    (mapTwo .nodeCode (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) eq.symmEq)) (.refl _)))
    ((mapTwo Lists.member eq (.refl _)).eqTrans (memHead _ _))

def State.bank (old : State Δ driver p i g s (Funding.terminal 21 .zero ctx) ctx pc w xs a book log refs kids vault)
    (negative : Proof Δ (mem ctx (neg Fresh.banks))) :
    let N := (source driver).budget p
    let t := pick ctx a (neg Fresh.banks)
    let r := pick ctx refs (neg Fresh.banks)
    let c := bankTree r (Birth.count s) (origin t)
    State Δ driver p (.unary .succ i) (tripMoves (Multi.bankMoves s g) t)
      (returnsTo (Multi.bankBoard N s g) t)
      (Annotation.left t) (push (sourceF r) (context r)) (.unary .succ (counter t))
      (Exit.branch (counter t) (Annotation.frame t))
      (shifted (Multi.bankArg (Birth.count s)) (origin t) (Annotation.deps t))
      (push (note c) (notes r)) book log (push (pointer c) (children r))
      (push c (Env.get vault (number r))) vault := by
  have run := old.live.state.run
  have key := Annotation.choose run.state.checked.inputs negative
  have hit := Links.choose run.active negative
  have pages := Ledger.draw (Multi.bankBase s) .one
    (Ledger.draw (index s g) (.numeral 3) run.state.pages)
  have saved := draw (Multi.bankBase s) .one (draw (index s g) (.numeral 3) old.saved)
  exact old.receiveAfter pages saved hit (Denials.bank run.state.checked.state key)
    (certifyBank _ _ _ hit)

def applyBank (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (step : Next Δ driver p i R) :
    Proof Δ (.imp (enabled Fresh.leafRule Replace.scanner x ctx) R) := by
  let F := enabled Fresh.leafRule Replace.scanner x ctx
  have info := bankFacts (branchAssumption (Δ := Δ) F)
  exact .impIntro (step (((old.extend F).rewrite (Proof.conjLeft info)).bank (.conjRight info)))
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
