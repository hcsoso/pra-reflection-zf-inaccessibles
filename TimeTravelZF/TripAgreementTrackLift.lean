import TimeTravelZF.TripAgreementTrackDenial

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Track
open Inputs Inputs.Archive Inputs.Archive.Links Inputs.Archive.Links.Cert
open Inputs.Archive.Links.Cert.Vault.Special
open Inputs.Archive.Links.Cert.Vault.Special.Support (clock)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check (header)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check.Origin
open Funding (required)
variable {log book vault shelf labels key : Term n}

open Exit Reindex Lowering Placement Funding Annotation
namespace Batch
variable {ctx xs ann refs ms tag : Term n}

open Cert.Retype

def liftAt (a : Term n) (old : Proof Δ (aligned testAt (baseAt N p s log y q) ctx xs ms))
    (lt : Proof Δ (inRange (imageOf Commute.targetLift ctx) i)) :
    Proof Δ (atIndex testAt (baseAt N p s log (Env.extended false y a) (push a q))
      (imageOf Commute.targetLift ctx) xs ms i) := by
  have hit := Retype.original lt
  exact Inputs.change (atPosition Commute.targetLift hit).symmEq (.refl _) (.refl _)
    (liftRow a (atRow old hit))

def mirrorAt {ref : Bool} (old : Proof Δ (aligned (mirror ref) .zero ctx xs ms))
    (lt : Proof Δ (inRange (imageOf Commute.targetLift ctx) i)) :
    Proof Δ (atIndex (mirror ref) .zero (imageOf Commute.targetLift ctx) xs ms i) :=
  mirrorIn ref _ (mirrorOut (atRow old (Retype.original lt)))

def liftMirror {ref : Bool} (old : Proof Δ (aligned (mirror ref) .zero ctx xs ms)) :
    Proof Δ (aligned (mirror ref) .zero (imageOf Commute.targetLift ctx) xs ms) := by
  have len := (Retype.length (Δ := Δ) Commute.targetLift ctx).symmEq
  exact Inputs.build ((Proof.conjLeft old).eqTrans len) ((Proof.conjLeft (Proof.conjRight old)).eqTrans len)
    (.impIntro (mirrorAt (PRA.under _ old) assumeEq))

def liftAll (a : Term n) (old : Proof Δ (allRows N p s log y q ctx xs ann refs ms)) :
    Proof Δ (allRows N p s log (Env.extended false y a) (push a q)
      (imageOf Commute.targetLift ctx) xs ann refs ms) := by
  have len := (Retype.length (Δ := Δ) Commute.targetLift ctx).symmEq
  have A := Proof.conjLeft old
  exact .conjIntro (Inputs.build ((Proof.conjLeft A).eqTrans len)
    ((Proof.conjLeft (Proof.conjRight A)).eqTrans len)
    (.impIntro (liftAt a (PRA.under _ A) assumeEq)))
    (.conjIntro (liftMirror (.conjLeft (.conjRight old))) (liftMirror (.conjRight (.conjRight old))))

def liftAndEnter (a : Term n) (old : Proof Δ (allRows N p s log y q ctx xs ann refs ms))
    (head : Proof Δ (condition N p s log (Env.extended false y a) (push a q) (hd d)
      x t r m (sourceF r) (Annotation.frame t) (tl d))) :
    Proof Δ (allRows N p s log (Env.extended false y a) (push a q)
      (push d (imageOf Commute.targetLift ctx)) (push x xs) (push t ann) (push r refs)
      (push (packet t r m) ms)) :=
  add (liftAll a old) head
end Batch
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
