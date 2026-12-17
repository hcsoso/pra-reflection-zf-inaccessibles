import TimeTravelZF.TripAgreementProofTreeRowsTransport

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace RebuildRows
open Library.Encode Source.Quote
open ObjectWalk Occurrence
variable {op : Program 2}
open Track.Batch (changeBody changeRight baseAt)
open Cert.Vault.Correspondence (agreement)
open Joint (mask maskPush)
open Library.Partial


def direction (rev : Bool) (op : Program 2) (k t v f y g : Term n) :=
  if rev then transport op k t f g v y else transport op k t g f y v

namespace Direction
variable {rev : Bool} (H : Proof Δ (direction rev op k t v f y g))
include H

def compatibleAt : Proof Δ (compatible g f) := by
  cases rev
  · exact shape (Transport.room H) (.conjLeft H)
  · exact Signature.reverse (shape (Transport.room H) (.conjLeft H))

def numbers : Proof Δ (agreement y v g f) := by
  cases rev
  · exact label (Transport.room H) (.conjLeft H) (.conjLeft (Transport.frames H))
  · exact (label (Transport.room H) (.conjLeft H) (.conjLeft (Transport.frames H))).symmEq

def tagAt : Proof Δ (.eq (hd g) (hd f)) := .conjLeft (Links.weak (compatibleAt H))

def both (tag : Proof Δ (.eq (hd f) (.numeral 9))) :
    Proof Δ (.conj (direction rev op k t v (lhs f) y (lhs g))
      (direction rev op k t v (rhs f) y (rhs g))) := by
  have src := (tagAt H).eqTrans tag
  cases rev
  · exact Transport.both H src
  · exact Transport.both H tag

def object (a : Term n) (tag : Proof Δ (.eq (hd f) (.numeral 10))) :
    Proof Δ (direction rev op k (.unary .pred t) (Env.extended false v a) (tl f)
      (Env.extended false y a) (tl g)) := by
  have src := (tagAt H).eqTrans tag
  cases rev
  · exact Transport.object H a src
  · exact Transport.object H a tag

def number (a : Term n) (tag : Proof Δ (.eq (hd f) (.numeral 11))) :
    Proof Δ (direction rev op k t (Env.extended true v a) (tl f)
      (Env.extended true y a) (tl g)) := by
  have src := (tagAt H).eqTrans tag
  cases rev
  · exact Transport.number H a src
  · exact Transport.number H a tag

def leaf (old : Proof Δ (valid N p s log y g x c)) (small : Proof Δ (Cert.terminalTag f)) :
    Proof Δ (valid N p s log v f x (node (header f x v (pointer c)) .zero .zero)) := by
  have src := Cert.terminalOf (tagAt H).symmEq small
  cases rev
  · exact promote (Transport.room H) (.conjLeft H) (Transport.frames H) old src
  · exact restore (Transport.room H) (.conjLeft H) (Transport.frames H) old small
end Direction

def startRestore (live : Proof Δ (inRange (Env.obj y) b)) (prem : Proof Δ (.eq z (Inst.result g b))) :
    Proof Δ (direction true instantiateIndex (pair g b) g
      (Env.extended false y (.binary objectAt y b)) g y z) :=
  packTransport (Rename.initial g b) ((Commute.launch instantiateIndex g b).symmEq.eqTrans prem.symmEq)
    (SlotMap.atInstance g live)

def startLift (g y a : Term n) :
    Proof Δ (direction false liftIndex (pair g .zero) g
      (Env.extended false y a) (.unary Commute.targetLift g) y g) := by
  let ys : Fin 1 → Term n := Fin.cases g Fin.elim0
  have e : Proof Δ (.eq (.unary Commute.targetLift g)
      (.binary (Commute.targetRename liftIndex) g .zero)) :=
    binaryComp _ (.proj 0) (.zero 1) ys (.equation (.proj 0 ys)) (.equation (.zero ys))
  exact packTransport (Rename.initial g .zero) ((Commute.launch liftIndex g .zero).symmEq.eqTrans e.symmEq)
    (SlotMap.atLift g y a)

end RebuildRows
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
