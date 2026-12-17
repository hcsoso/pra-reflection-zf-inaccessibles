import TimeTravelZF.TripAgreementProofTreeObjectBindings
import TimeTravelZF.TripAgreementSlotFrames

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


/-- The numerical projection starts at depth zero on each side. The
object renaming may have started higher in the proof. -/
def label (room : Rename.Room Δ g t k)
    (eq : Proof Δ (.eq (Rename.Target.entry op g t k) z))
    (nums : Proof Δ (.eq (Env.nums w) (Env.nums v))) :
    Proof Δ (agreement w v g z) := by
  let a := Env.nums w
  let b := Env.nums v
  let u := pair g a
  let y := pair z b
  have ok := Cert.Vault.Dynamic.Project.pack eq room.fits
    (Rename.initial g a) (Rename.initial z b)
    ((Walk.beginAt g a).depth.eqTrans (Walk.beginAt z b).depth.symmEq)
    ((pairFields.right _ _).eqTrans (nums.eqTrans (pairFields.right _ _).symmEq))
  have value := Cert.Vault.Dynamic.Project.earlier
    (Cert.Vault.Dynamic.Project.all op k u y
      (.unary .succ (Cert.Vault.Dynamic.Project.index g t g g z z))) (withinSelf _) ok
  exact (Walk.start true g a).eqTrans (value.eqTrans (Walk.start true z b).symmEq)

def shape (room : Rename.Room Δ g t k)
    (eq : Proof Δ (.eq (Rename.Target.entry op g t k) z)) :
    Proof Δ (compatible g z) :=
  Links.join (Signature.earlier (Signature.all op k (.unary .succ (pair g t)))
    (withinSelf _) room.fits) (Links.formulaEq eq)

def terminal (same : Proof Δ (compatible f g)) (link : Proof Δ (agreement y v f g))
    (old : Proof Δ (valid N p s log y f x c))
    (small : Proof Δ (Cert.terminalTag g))
    (move : ∀ {P : Formula n} {a m : Term n},
      Proof (P :: Δ) (Joint.valid a f s m (Env.obj y)) →
      Proof (P :: Δ) (Joint.valid a g s m (Env.obj v))) :
    Proof Δ (valid N p s log v g x (node (header g x v (pointer c)) .zero .zero)) := by
  let P : Formula n := Formula.eq (hd g) (.numeral 8)
  have tag : Proof (P :: Δ) P := assumeEq
  have before := (PRA.under P (Proof.conjLeft (Links.weak same))).eqTrans tag
  have prior := Proof.impElim (PRA.under P (Track.Batch.take (ProofTree.active old))) before
  have body := Proof.conjRight (Proof.conjRight (Proof.conjRight prior))
  have whole := changeRight (tagShape before).symmEq (ObjectWalk.Reverse.negate body)
  have moved := Joint.neg (changeRight (tagShape tag) (move whole))
  exact leaf (Track.Batch.give (.impIntro (changeBody (PRA.under P same) (PRA.under P link)
    tag prior moved))) small

def restore (room : Rename.Room Δ g t k)
    (eq : Proof Δ (.eq (Rename.Target.entry op g t k) z))
    (frames : Proof Δ (SlotMap.frames op k t v y))
    (old : Proof Δ (valid N p s log y z x c))
    (small : Proof Δ (Cert.terminalTag g)) :
    Proof Δ (valid N p s log v g x (node (header g x v (pointer c)) .zero .zero)) := by
  refine terminal (Signature.reverse (shape room eq))
    (label room eq (.conjLeft frames)).symmEq old small ?_
  intro P a m h
  exact Restore.joint ⟨PRA.under P room.fits,PRA.under P room.cap⟩ (PRA.under P eq)
    (PRA.under P (.conjRight frames)) h

end RebuildRows
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
