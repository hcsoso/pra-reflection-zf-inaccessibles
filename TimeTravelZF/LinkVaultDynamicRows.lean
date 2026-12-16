import TimeTravelZF.LinkVaultDynamicLift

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
namespace Dynamic
open Library.Partial.Walk
variable {src : Bool} {R : Formula n}
open Frozen Frozen.Shadow Correspondence
variable {zs shelf : Term n} {driver : Program 4}
local notation "numeric" => Library.Partial.Walk.code
open Cert.Retype
def liftRowLabel (y : Term n) (old : Proof Δ (row Cert.testRow (pair s g) f x c))
    (sh : Proof Δ (row Shadow.testRow (pair w .zero) f c z)) :
    Proof Δ (row Shadow.testRow (pair (Env.extended false w y) .zero)
      (.unary Commute.targetLift f) (.unary Retype.liftCode c) z) := by
  have ok := (Test.correct _ Cert.freeRow).take ((Cert.rowEq _ _ _ _ _).symmEq.eqTrans old)
  rw [Cert.instRow] at ok
  have eq := Proof.conjLeft (Cert.identify (Proof.conjLeft ok))
  have moved := Route.retype ok (Links.join (formulaEq eq.symmEq) (liftCompatible _)) (Shadow.get sh)
  exact Shadow.put (Shadow.change (lifting _ y _) (Route.replace (Retype.liftEq c) moved))

def labelAt (y : Term n) (old : Proof Δ (Cert.covers s g ctx xs kids))
    (sh : Proof Δ (Shadow.covers w ctx kids zs))
    (lt : Proof Δ (inRange (imageOf Commute.targetLift ctx) i)) :
    Proof Δ (atIndex Shadow.testRow (pair (Env.extended false w y) .zero)
      (imageOf Commute.targetLift ctx) (imageOf Retype.liftCode kids) zs i) := by
  have hit := Retype.original lt
  have bound : Proof Δ (inRange kids i) :=
    replaceBound (Proof.conjLeft (Proof.conjRight old)).symmEq (.refl _) hit
  exact Inputs.change (atPosition Commute.targetLift hit).symmEq
    (atPosition Retype.liftCode bound).symmEq (.refl _)
    (liftRowLabel y (atRow old hit) (atRow sh hit))

def liftLabels (y : Term n) (old : Proof Δ (Cert.covers s g ctx xs kids))
    (sh : Proof Δ (Shadow.covers w ctx kids zs)) :
    Proof Δ (Shadow.covers (Env.extended false w y)
      (imageOf Commute.targetLift ctx) (imageOf Retype.liftCode kids) zs) := by
  have len := (Retype.length (Δ := Δ) Commute.targetLift ctx).symmEq
  exact Inputs.build ((Retype.length Retype.liftCode kids).eqTrans ((Proof.conjLeft sh).eqTrans len))
    ((Proof.conjLeft (Proof.conjRight sh)).eqTrans len)
    (.impIntro (labelAt y (PRA.under _ old) (PRA.under _ sh) assumeEq))
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
