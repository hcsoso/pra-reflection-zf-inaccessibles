import TimeTravelZF.TripAgreementPromoteInduction
import TimeTravelZF.TripAgreementProofTreeRowsLabel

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


def promote (room : Rename.Room Δ g t k)
    (eq : Proof Δ (.eq (Rename.Target.entry op g t k) z))
    (frames : Proof Δ (SlotMap.frames op k t y v))
    (old : Proof Δ (valid N p s log y g x c))
    (small : Proof Δ (Cert.terminalTag g)) :
    Proof Δ (valid N p s log v z x (node (header z x v (pointer c)) .zero .zero)) := by
  have same := shape room eq
  refine terminal same (label room eq (.conjLeft frames)) old
    (Cert.terminalOf (.conjLeft (Links.weak same)) small) ?_
  intro P a m h
  exact Promote.joint ⟨PRA.under P room.fits,PRA.under P room.cap⟩ (PRA.under P eq)
    (PRA.under P (.conjRight frames)) h

def instanceLeaf (live : Proof Δ (inRange (Env.obj y) b))
    (prem : Proof Δ (.eq z (Inst.result g b)))
    (old : Proof Δ (valid N p s log y z x c))
    (small : Proof Δ (Cert.terminalTag g)) :
    let v := Env.extended false y (.binary objectAt y b)
    Proof Δ (valid N p s log v g x (node (header g x v (pointer c)) .zero .zero)) :=
  restore (Rename.initial g b) ((Commute.launch instantiateIndex g b).symmEq.eqTrans prem.symmEq)
    (SlotMap.atInstance g live) old small

def liftLeaf (a : Term n) (old : Proof Δ (valid N p s log y g x c))
    (small : Proof Δ (Cert.terminalTag g)) :
    let v := Env.extended false y a
    let z := Term.unary Commute.targetLift g
    Proof Δ (valid N p s log v z x (node (header z x v (pointer c)) .zero .zero)) := by
  let ys : Fin 1 → Term n := Fin.cases g Fin.elim0
  have e : Proof Δ (.eq (.unary Commute.targetLift g)
      (.binary (Commute.targetRename liftIndex) g .zero)) :=
    binaryComp _ (.proj 0) (.zero 1) ys (.equation (.proj 0 ys)) (.equation (.zero ys))
  exact promote (Rename.initial g .zero) ((Commute.launch liftIndex g .zero).symmEq.eqTrans e.symmEq)
    (SlotMap.atLift g y a) old small

end RebuildRows
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
