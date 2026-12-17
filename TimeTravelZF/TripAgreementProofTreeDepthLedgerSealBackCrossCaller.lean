import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackCrossPlay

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

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}

open Annotation (origin)
open Support.Check.Origin (Answer second unbind colHole colMatrix)
open Support.Check.Scope (bodyOf)
variable {images : Term n}

def crossCaller (N k q s g : Term n)
    (call : Proof Δ (Track.caller N p (post N s g .zero) log (sourceF r) x t r
      (Annotation.frame t) images h y v))
    (paid : Proof Δ (Internal.lower N (required (tagTerm 10 (targetJoin a (targetJoin b (neg h))))))) :
    let note := moved (priorPoint N q k) (Support.marked N s g) t
    Proof Δ (Track.caller N p (crossed N s g q k) log (sourceF r) (.binary sendCode x (offset s))
      note r (Annotation.frame note) (Travel.shift images (offset s)) h y (Travel.shift v (offset s))) := by
  have e : Proof Δ (entryAt N p (post N s g .zero) log y v (neg h) x t r images) :=
    Track.Batch.transfer (.refl _) (.refl _) (tailEq (.numeral 8) h).symmEq
      (.impIntro (PRA.under _ call))
  have creditEq : Proof Δ (.eq (credit (priorPoint N q k)) N) :=
    Annotation.head (Annotation.tail (pairFields.right _ _))
  have bd := second (second (unbind (withinSelf (Δ := Δ)
    (Denials.rank (tagTerm 10 (targetJoin a (targetJoin b (neg h))))))))
  have entry := Match.changeShift (crossWidth N s g)
    (entryPaid (d := Birth.mark N (originAt N s g)) (v := priorPoint N q k) (j := .unary .pred q)
      (z := q) e (replaceBound creditEq.symmEq (.refl _) paid) bd)
  exact .impElim (Track.Batch.transfer (.refl _) (.refl _) (tailEq (.numeral 8) _) entry) (headEq _ _)

def crossNote (N g s t out : Term n) :=
  let w := Annotation.frame t
  moved (priorPoint N (rep w) (Exit.key w)) (Support.marked N (restored N s t) (seedAt N g s t))
    (denialNote N s t out)

def crossTarget (w : Term n) :=
  tagTerm 10 (targetJoin (joinCode 1 .zero (.numeral 2)) (colMatrix (snd (bodyOf w))))

def finalCaller
    (data : Answer Δ N s (sourceF r) t r (colHole (fst (bodyOf (Annotation.frame t))) (snd (bodyOf (Annotation.frame t))))
      (snd (bodyOf (Annotation.frame t))) .one)
    (parts : Proof Δ (SetLog.parts labels N p s log t arg out 5)) :
    let w := Annotation.frame t
    let q := rep w
    let x := Cert.sent (origin t) arg
    let z := pointerOf out
    let u := crossNote N g s t out
    let l := offset (restored N s t)
    let y := LeftPlan.envOf out x
    Proof Δ (Track.caller N p (finalBoard N g s t) log (sourceF (refAt z)) (.binary sendCode (no q x) l)
      u (refAt z) (Annotation.frame u) (Travel.shift (Travel.shift (Track.Batch.images z) (shift q)) l)
      (crossTarget w) y (Travel.shift (Travel.shift (Env.obj y) (shift q)) l)) :=
  crossCaller N _ _ _ _ (denial data (.conjRight parts)) data.paid

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
