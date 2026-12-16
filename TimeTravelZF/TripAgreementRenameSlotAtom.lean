import TimeTravelZF.TripAgreementRenameSlot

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
open Archive.Links.Cert.Vault.Special.Support.Check
open Archive.Links.Cert.Vault.Special.Mixed (boardFor)
open Joint (valid)

def openedPair (tag : Nat) (lt : tag < 3)
    (ok : Proof Δ (Mixed.ready s r h x m))
    (arg : Proof Δ (Travel.slot x i b)) (wit : Proof Δ (agrees (boardFor s r) u v)) :
    let B := width (Annotation.page r)
    let atom := joinCode tag .zero (.unary .succ i)
    Proof Δ (valid atom atom (boardFor s r) (push u x) (push v (shift m B))) := by
  let B := width (Annotation.page r)
  have here := Grid.inside arg
  have flag := (mapTwo getDefault (Proof.conjRight ok) (.refl i)).eqTrans (Joint.marked here)
  have there := Joint.present flag
  have L := lookupFirst (Δ := Δ) u x
  have R := lookupFirst (Δ := Δ) v (shift m B)
  have A := consSlot u arg
  have C := consSlot v (available (replaceBound (Rows.movedSize B (.refl _)).symmEq (.refl _) there))
  exact .conjIntro (pairIntro tag lt
    (Occurrence.transport (Inputs.value L).symmEq (Inputs.value R).symmEq wit)
    (Occurrence.transport (Inputs.value A).symmEq (Inputs.value C).symmEq (rowAfterReturn ok arg)))
    (Joint.scopedPair tag lt (Grid.inside L) (Grid.inside A) (Grid.inside R) (Grid.inside C))

def insertAtom (tag : Nat) (lt : tag < 3)
    (ok : Proof Δ (Mixed.ready s r h (Env.obj w) m))
    (sc : Proof Δ (Scope.shape w)) (wit : Proof Δ (agrees (boardFor s r) u v)) :
    let B := width (Annotation.page r)
    let atom := joinCode tag .zero .one
    Proof Δ (valid atom atom (boardFor s r) (push u (Env.obj w)) (push v (shift m B))) :=
  openedPair tag lt ok (firstRep sc) wit
end Relabel
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
