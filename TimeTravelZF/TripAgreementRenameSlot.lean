import TimeTravelZF.TripAgreementRenameRequestTrigger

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

def consSlot (a : Term n) (hit : Proof Δ (Travel.slot x i b)) :
    Proof Δ (Travel.slot (push a x) (.unary .succ i) b) :=
  (lookupSame (dropCons _ _ _)).eqTrans hit

def firstRep (sc : Proof Δ (Scope.shape w)) :
    Proof Δ (Travel.slot (Env.obj w) .zero (rep w)) :=
  cellSlot ((dropZero _).eqTrans (PairRange.nonempty (.conjLeft sc)).symmEq)

def tailSlot (sc : Proof Δ (Scope.shape w)) (arg : Proof Δ (Travel.slot (Scope.argsOf w) i b)) :
    Proof Δ (Travel.slot (Env.obj w) (.unary .succ i) b) :=
  (mapTwo Lists.lookup (PairRange.nonempty (.conjLeft sc)).symmEq (.refl _)).eqTrans
    (consSlot (rep w) arg)

def plusTwo (i : Term n) :
    Proof Δ (.eq (plus i (.numeral 2)) (.unary .succ (.unary .succ i))) :=
  (addSucc i .one).eqTrans (mapOne .succ ((addSucc i .zero).eqTrans (mapOne .succ (addZero i))))

def insertSlot (a : Term n) (sc : Proof Δ (Scope.shape w)) :
    Proof Δ (Travel.slot (push a (Env.obj w)) .one (rep w)) :=
  consSlot a (firstRep sc)

def collectSlot (a : Term n) (sc : Proof Δ (Scope.shape w))
    (arg : Proof Δ (Travel.slot (Scope.argsOf w) i b)) :
    Proof Δ (Travel.slot (push a (Env.obj w)) (plus i (.numeral 2)) b) :=
  (mapTwo Lists.lookup (.refl _) (plusTwo i)).eqTrans (consSlot a (tailSlot sc arg))

def rowAfterReturn (ok : Proof Δ (Mixed.ready s r h x m)) (arg : Proof Δ (Travel.slot x i b)) :
    let B := width (Annotation.page r)
    Proof Δ (agrees (boardFor s r) b (Env.get (shift m B) i)) := by
  have here := Grid.inside arg
  have flag := (mapTwo getDefault (Proof.conjRight ok) (.refl i)).eqTrans (Joint.marked here)
  have there := Joint.present flag
  have link := Mixed.meet (Proof.conjLeft ok) here (Mixed.reflexive ok there)
  exact Occurrence.transport (Inputs.value arg) (Rows.shifted _ (.refl _) there)
    (Agreement.deliver _ _ _ link)
end Relabel
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
