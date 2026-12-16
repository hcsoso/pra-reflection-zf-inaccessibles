import TimeTravelZF.TripAgreementMixedOpen

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Mixed
open Joint
open Archive.Links.Cert.Vault.Special (frameAt advanceWidth)
open Archive.Links.Cert.Vault.Special.Mixed (note)

def initialized (s t fr : Term n) := ready s t (Env.obj fr) (Env.obj fr) (Env.obj fr)

def insertion (N x y h c : Term n) (live : Proof Δ (Env.live (count s) (Env.obj w))) :
    let u := output N s x (.numeral 2)
    let v := post N u y .zero
    let leftF := frameAt w (count s) h c 3 1
    let rightF := frameAt w (count s) h c 4 1
    Proof Δ (.conj (initialized (post N v y .zero) (note N u y leftF) leftF)
      (initialized (post N v y .zero) (note N v y rightF) rightF)) := by
  let u := output N s x (.numeral 2)
  exact .conjIntro
    (later N y (.numeral 2) (born N y _ (Rows.frameLive N x h c 3 1 2 (by decide) live)))
    (born N y _ (Env.enlarge (Rows.frameLive N x h c 4 1 2 (by decide) live)
      (fitOfGap (advanceWidth N u y 2).symmEq)))

def collection (N x h c : Term n) (live : Proof Δ (Env.live (count s) (Env.obj w))) :
    let u := output N s x (.numeral 4)
    let fr := frameAt w (count s) h c 5 5
    Proof Δ (initialized (post N u x .zero) (note N u x fr) fr) :=
  born N x _ (Rows.frameLive N x h c 5 5 4 (by decide) live)
end Mixed
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
