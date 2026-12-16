import TimeTravelZF.TripAgreementRenameRequestFrame

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Relabel
open Rename (act)
variable {op : Program 2}
open Joint (valid)
open Archive.Links.Cert.Vault.Special (frameAt)
open Archive.Links.Cert.Vault.Special.Mixed (note)

def needs (f g s w j : Term n) :=
  Formula.conj (inRange (Env.obj w) j)
    (valid (tagTerm 10 f) (tagTerm 10 g) s (Env.obj w) (Env.obj w))

def pending (f g s r w j : Term n) :=
  Formula.conj (Mixed.initialized s r w)
    (request f g s (Env.obj w) (Env.obj w) .zero j .zero j)

def prepare (ok : Proof Δ (Mixed.initialized s r (Env.saved w a t)))
    (arg : Proof Δ (needs f g s (Env.saved w a t) j)) :
    Proof Δ (pending f g s r (Env.saved w a t) j) :=
  .conjIntro ok (atFrame ok (.conjLeft arg) (.conjRight arg))

def insertion (N x y h c : Term n) (live : Proof Δ (Env.live (count s) (Env.obj w))) :
    let u := output N s x (.numeral 2)
    let v := post N u y .zero
    let out := post N v y .zero
    let L := frameAt w (count s) h c 3 1
    let R := frameAt w (count s) h c 4 1
    Proof Δ (needs f g out L i) → Proof Δ (needs a b out R j) →
    Proof Δ (.conj (pending f g out (note N u y L) L i)
      (pending a b out (note N v y R) R j)) := by
  intro u v out L R left right
  have init := Mixed.insertion N x y h c live
  exact .conjIntro (prepare (.conjLeft init) left) (prepare (.conjRight init) right)

def collection (N x h c : Term n) (live : Proof Δ (Env.live (count s) (Env.obj w))) :
    let u := output N s x (.numeral 4)
    let fr := frameAt w (count s) h c 5 5
    Proof Δ (needs f g (post N u x .zero) fr j) →
    Proof Δ (pending f g (post N u x .zero) (note N u x fr) fr j) :=
  fun arg => prepare (Mixed.collection N x h c live) arg
end Relabel
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
