import TimeTravelZF.BoundaryTableNestedPathFields

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Path
open PairRange

namespace Retain

namespace PhysicalReturn
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested renaming test → physicalTest
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Restore (relation)
open ObjectWalk
open Depth.Ledger.Floyd (boardClosed)
variable {k : Nat} {key H out : Term n}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Restore
def atPair (F : Frame k Δ H r d i N p s log key t v (joinCode 9 a b) x c h m y (joinCode 9 f g))
    (old : Proof Δ (input k N p s log t v (joinCode 9 a b) x c h y (joinCode 9 f g))) :
    Proof Δ (Parametric.valid (physicalTest k) N p s log v (joinCode 9 a b) x (output H d i r)) := by
  have lt := smallerChildren (Proof.conjRight old)
  have both := pairRelation (Proof.conjRight (Proof.conjLeft old))
  have kids := Parametric.split (Proof.conjRight old)
  have L := F.child (.conjLeft lt) (fitOfGap (zeroAdd _)) (toLeft F.eq)
    (.conjIntro (.conjLeft (.conjLeft old)) (.conjLeft both))
    (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft (.conjRight kids)))
  have B := F.child (.conjRight lt) (withinSelf _) (toRight F.eq)
    (.conjIntro (.conjLeft (.conjLeft old)) (.conjRight both))
    (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight (.conjRight kids)))
  exact F.finish (paired (headEq _ _) _ _) (replaceHead (.conjLeft kids) (TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.combine _ (unpackTree L) (unpackTree B)))

def atObject (F : Frame k Δ H r d i N p s log key t v (tagTerm 10 f) x c h m y (tagTerm 10 g))
    (old : Proof Δ (input k N p s log t v (tagTerm 10 f) x c h y (tagTerm 10 g))) :
    Proof Δ (Parametric.valid (physicalTest k) N p s log v (tagTerm 10 f) x (output H d i r)) := by
  have kids := Parametric.object (Proof.conjRight old)
  have dir := objectRelation (Proof.conjRight (Proof.conjLeft old)) (Proof.conjLeft (Proof.conjRight kids))
  have B := F.child (.conjLeft (smallerChildren (.conjRight old))) (fitOfGap (zeroAdd _))
    (toObject F.eq) (.conjIntro (.conjLeft (.conjLeft old)) dir) (.conjRight (.conjRight kids))
  exact F.finish (obj (headEq _ _) _ _)
    (replaceHead (.conjLeft kids) (TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.packObject _ _ (.conjLeft (.conjRight kids)) (unpackTree B)))

def atNumber (F : Frame k Δ H r d i N p s log key t v (tagTerm 11 f) x c h m y (tagTerm 11 g))
    (old : Proof Δ (input k N p s log t v (tagTerm 11 f) x c h y (tagTerm 11 g))) :
    Proof Δ (Parametric.valid (physicalTest k) N p s log v (tagTerm 11 f) x (output H d i r)) := by
  have kids := Parametric.number (Proof.conjRight old)
  have dir := numberRelation (lhs x) (Proof.conjRight (Proof.conjLeft old))
  have B := F.child (.conjLeft (smallerChildren (.conjRight old))) (fitOfGap (zeroAdd _))
    (toNumber F.eq) (.conjIntro (.conjLeft (.conjLeft old)) dir) (.conjRight kids)
  exact F.finish (num (headEq _ _) _ _) (replaceHead (.conjLeft kids) (TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.packNumber _ _ (unpackTree B)))

def atLeaf (F : Frame k Δ H r d i N p s log key t v f x c h m y g)
    (old : Proof Δ (input k N p s log t v f x c h y g))
    (stop : Proof Δ (Cert.terminalTag f)) :
    Proof Δ (Parametric.valid (physicalTest k) N p s log v f x (output H d i r)) :=
  F.finish (terminal stop _ _) (terminalTree old stop)


end PhysicalReturn
end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
