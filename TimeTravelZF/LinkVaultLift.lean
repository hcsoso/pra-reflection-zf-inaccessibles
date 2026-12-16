import TimeTravelZF.LinkLiftRows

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

def State.openWitness (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (en : Proof Δ (enabled witnessRule Replace.scanner x ctx)) :
    let d := argument x
    let y := witnessValue ctx xs d
    let c := lhs (pick ctx kids (tagTerm 10 d))
    State Δ driver p (.unary .succ i) (moveList g s) (board ((source driver).budget p) g s)
      (lhs x) (push d (imageOf Commute.targetLift ctx)) pc (Env.extended false w (lhs y))
      (push (rhs y) xs) (push (note c) a) book log (push (pointer c) refs)
      (push c (imageOf Retype.liftCode kids)) vault := by
  have run := old.live.state.run
  have ann := Annotation.draw (index s g) .zero run.state.checked.inputs
  have certs := drawList (index s g) .zero old.live.certs
  exact old.recoverWitness en (Retype.liftTail ann run.active certs)

def applyWitness (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (step : Next Δ driver p i R) :
    Proof Δ (.imp (enabled witnessRule Replace.scanner x ctx) R) :=
  .impIntro (step ((old.extend _).openWitness (branchAssumption _)))
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
