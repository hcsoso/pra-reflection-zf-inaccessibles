import TimeTravelZF.TripAgreementTrackPage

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

def branchObjects (pc w : Term n) :
    Proof Δ (.eq (Env.obj (Exit.branch pc w)) (Env.obj w)) := by
  have e := Exit.branchEq (Δ := Δ) pc w
  exact mapOne .leftCode ((Env.bindingsEq _).eqTrans
    (Annotation.tail (Annotation.tail (Annotation.tail e))))

def branchCaller (pc : Term n) (old : Proof Δ (caller N p s log f x t r w m g y (Env.obj y))) :
    Proof Δ (caller N p s log f x t r w m g (Exit.branch pc y) (Env.obj (Exit.branch pc y))) := by
  have B := Proof.conjRight old
  have C := Proof.conjRight B
  have V := Proof.conjRight C
  have e := branchObjects (Δ := Δ) pc y
  exact .conjIntro (.conjLeft old) (.conjIntro (.conjLeft B)
    (.conjIntro ((Proof.conjLeft C).eqTrans
      (Vault.Frozen.codeEq (Vault.Frozen.branchNumbers _ _).symmEq (.refl _)))
      (.conjIntro (ObjectWalk.Pass.bindings (.refl _) e (.conjLeft V))
        (ObjectWalk.Pass.bindings (.refl _) (mapTwo (Lists.transform (.proj 1)) e (.refl .one))
          (.conjRight V)))))

def returnTail (a d v j z pc : Term n)
    (saved : Proof Δ (allRows N p (view s u) log y (Env.obj y) ctx xs ann refs ms)) :
    let w := Exit.branch pc y
    Proof Δ (allRows N p (result s a d u v j z) log w (Env.obj w) ctx xs ann refs ms) :=
  advance (fun h => branchCaller pc h) (restoreRows a d v j z saved)

def returnPage (sArg : Term n)
    (saved : Proof Δ (allRows N p (view s (Annotation.page t)) log (Annotation.frame t)
      (Env.obj (Annotation.frame t)) (Links.context r) (Annotation.deps t) (notes r) (children r) ms))
    (head : Proof Δ (entryAt N p (Mixed.boardFor s t) log (Exit.branch (counter t) (Annotation.frame t))
      (Env.obj (Exit.branch (counter t) (Annotation.frame t))) (sourceF r) (sent (origin t) sArg)
      (moved (keyData t) (Annotation.page t) b) c m)) :
    let w := Exit.branch (counter t) (Annotation.frame t)
    let note := moved (keyData t) (Annotation.page t) b
    Proof Δ (allRows N p (Mixed.boardFor s t) log w (Env.obj w)
      (push (sourceF r) (Links.context r)) (push (sent (origin t) sArg) (Annotation.deps t))
      (push note (notes r)) (push c (children r)) (push (packet note c m) ms)) :=
  add (returnTail _ _ _ _ _ _ saved) head
end Batch
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
