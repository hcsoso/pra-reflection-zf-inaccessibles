import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBody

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
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace Seal.Body
variable {tape more bound limit : Term n}
open TriggerDraw (verified)
open Minimum.Reply (front)

def save (g : Term n) (E : Extends (rise labels) (rise next)) (T : Extends (rise tape) (rise more))
    (lt : Proof Δ (Internal.lower limit bound)) (sync : Proof Δ (Stay.synced labels s))
    (h : Proof Δ (holds labels tape bound N p s log w f x c)) :
    Proof Δ (holds next more limit N p (view (Exit.dst N s g) (Exit.page N s g)) log w f x c) := by
  have old := Proof.conjLeft h
  have rest := Proof.conjRight h
  have flags := Proof.conjRight (Proof.conjRight rest)
  have facts := Proof.conjLeft flags
  have tail := Proof.conjRight flags
  refine .conjIntro (Move.save g old) (.conjIntro (Transport.save g old (.conjLeft rest))
    (.conjIntro (.conjLeft (.conjRight rest)) (.conjIntro (Stay.cut g E old sync facts)
      (.conjIntro (PhysicalRows.save g old (.conjLeft tail))
        (Keep.rows ?_ E ?_ T lt old sync facts (.conjRight tail))))))
  · rw [Cert.riseView,Cert.risePage]
    exact Stay.save _ _ _ _
  · rw [Cert.riseView,Cert.risePage]
    exact Track.Batch.savePage _ _ _ _

def archive (t : Term n) (E : Extends (rise labels) (rise next)) (T : Extends (rise tape) (rise more))
    (sync : Proof Δ (Stay.synced labels (view s u)))
    (h : Proof Δ (holds labels tape bound N p (view s u) log w f x c))
    (moved : Proof Δ (Context.checks N p (view t u) log w (push f .zero) (push x .zero) (push c .zero))) :
    Proof Δ (holds next more bound N p (view t u) log w f x c) := by
  have old := Proof.conjLeft h
  have rest := Proof.conjRight h
  have flags := Proof.conjRight (Proof.conjRight rest)
  have facts := Proof.conjLeft flags
  have tail := Proof.conjRight flags
  refine .conjIntro moved (.conjIntro (Transport.archive t old (.conjLeft rest))
    (.conjIntro (.conjLeft (.conjRight rest)) (.conjIntro (Stay.keep t E old sync facts)
      (.conjIntro (PhysicalRows.archive t old (.conjLeft tail))
        (Keep.rows ?_ E ?_ T (fitOfGap (addZero _)) old sync facts (.conjRight tail))))))
  · rw [Cert.riseView,Cert.riseView]
    exact Stay.archive _ _ _
  · rw [Cert.riseView,Cert.riseView]
    exact Track.Batch.sameView _ _ _

def draw (a k : Term n) (E : Extends (rise labels) (rise next)) (T : Extends (rise tape) (rise more))
    (sync : Proof Δ (Stay.synced labels (view s u)))
    (h : Proof Δ (holds labels tape bound N p (view s u) log w f x c)) :
    Proof Δ (holds next more bound N p (view (output N s a k) u) log w f x c) :=
  archive _ E T sync h (Move.drawSaved _ _ (.conjLeft h))

def trip (a d b v j z : Term n) (sync : Proof Δ (Stay.synced labels (view s u)))
    (h : Proof Δ (holds labels tape bound N p (view s u) log w f x c)) :
    Proof Δ (holds labels tape bound N p (view (result s a d b v j z) u) log w f x c) :=
  archive _ (fun h => h) (fun h => h) sync h (Move.tripSaved _ _ _ _ _ _ (.conjLeft h))

def restore (a d v j z : Term n) (sync : Proof Δ (Stay.synced labels (view s u)))
    (h : Proof Δ (holds labels tape bound N p (view s u) log w f x c)) :
    Proof Δ (holds labels tape bound N p (result s a d u v j z) log w f x c) := by
  have old := Proof.conjLeft h
  have rest := Proof.conjRight h
  have flags := Proof.conjRight (Proof.conjRight rest)
  have facts := Proof.conjLeft flags
  have tail := Proof.conjRight flags
  exact .conjIntro (Move.restore _ _ _ _ _ old) (.conjIntro (Transport.restore _ _ _ _ _ old (.conjLeft rest))
    (.conjIntro (.conjLeft (.conjRight rest)) (.conjIntro (Stay.resume _ _ _ _ _ old sync facts)
      (.conjIntro (PhysicalRows.restore _ _ _ _ _ old (.conjLeft tail))
        (Keep.resume _ _ _ _ _ old sync facts (.conjRight tail))))))

end Seal.Body
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
