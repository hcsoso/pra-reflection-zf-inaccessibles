import TimeTravelZF.LinkLiftImage

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Retype
def original (lt : Proof Δ (inRange (imageOf Commute.targetLift ctx) i)) :
    Proof Δ (inRange ctx i) :=
  replaceBound (length _ _) (.refl _) lt

def inputsAt (old : Proof Δ (aligned Annotation.test (world N p s) ctx xs a))
    (lt : Proof Δ (inRange (imageOf Commute.targetLift ctx) i)) :
    Proof Δ (atIndex Annotation.test (world N p s) (imageOf Commute.targetLift ctx) xs a i) := by
  have hit := original lt
  exact Inputs.change (atPosition Commute.targetLift hit).symmEq (.refl _) (.refl _)
    (Archive.retarget (weak (Vault.liftCompatible _)) (atRow old hit))

def linksAt (old : Proof Δ (availableNow log ctx a refs))
    (lt : Proof Δ (inRange (imageOf Commute.targetLift ctx) i)) :
    Proof Δ (atIndex Links.test (scope log) (imageOf Commute.targetLift ctx) a refs i) := by
  have hit := original lt
  exact Inputs.change (atPosition Commute.targetLift hit).symmEq (.refl _) (.refl _)
    (link (Vault.liftCompatible _) (atRow old hit))

def certsAt (old : Proof Δ (covers (world N p s) (scope log) ctx xs kids))
    (lt : Proof Δ (inRange (imageOf Commute.targetLift ctx) i)) :
    Proof Δ (atIndex testRow (pair (world N p s) (scope log))
      (imageOf Commute.targetLift ctx) xs (imageOf liftCode kids) i) := by
  have hit := original lt
  have bound : Proof Δ (inRange kids i) :=
    replaceBound (Proof.conjLeft (Proof.conjRight old)).symmEq (.refl _) hit
  exact Inputs.change (atPosition Commute.targetLift hit).symmEq (.refl _)
    (atPosition liftCode bound).symmEq (liftRow (atRow old hit))

def liftTail (ann : Proof Δ (aligned Annotation.test (world N p s) ctx xs a))
    (links : Proof Δ (availableNow log ctx a refs))
    (certs : Proof Δ (covers (world N p s) (scope log) ctx xs kids)) :
    Vault.Lifted Δ N p s log ctx xs a refs (imageOf liftCode kids) := by
  have len := (length (Δ := Δ) Commute.targetLift ctx).symmEq
  have sizeX := (Proof.conjLeft ann).eqTrans len
  have sizeA := (Proof.conjLeft (Proof.conjRight ann)).eqTrans len
  have sizeR := (Proof.conjLeft (Proof.conjRight links)).eqTrans len
  have sizeK := (length (Δ := Δ) liftCode kids).eqTrans
    ((Proof.conjLeft (Proof.conjRight certs)).eqTrans len)
  exact ⟨Inputs.build sizeX sizeA (.impIntro (inputsAt (PRA.under _ ann) assumeEq)),
    Inputs.build sizeA sizeR (.impIntro (linksAt (PRA.under _ links) assumeEq)),
    Inputs.build sizeX sizeK (.impIntro (certsAt (PRA.under _ certs) assumeEq))⟩
end Retype
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
