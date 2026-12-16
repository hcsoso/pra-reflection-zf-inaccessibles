import TimeTravelZF.TripAgreementProofTreeDepthDeepCalc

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
namespace Deep
open Context (usable)
open Cert (sent)

variable (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (guard : Proof Δ (state log trees ctx xs cs))
include old guard

def toGap {a b : Num} (same : Builds Δ (Encode.env Γ) ctx) (hit : F.lt a b ∈ Γ)
    (denied : Proof Δ (mem ctx (neg (tagTerm 11 (Calc.gapBody (val (num a)) (val (num b))))))) :
    let d : Term n := pair (joinCode 3 (.unary liftNumber (val (num a))) Calc.nextVar0)
      (.unary liftNumber (val (num b)))
    let k := Calc.difference w (val (num a)) (val (num b))
    Proof Δ (returned log trees ctx ann refs cs (tagTerm 11 (tagTerm 6 d)) (Calc.witness k)
      (Calc.tree w d k)) := by
  have fact := Truth.less (Truth.comparison (current old guard) same hit)
  exact invoke old guard denied (Calc.treeValid _)
    (equalityTree (Encode.tag 6 (Encode.join
      (Encode.tag 3 (Encode.join (Shift.quoted a).symmEq (Encode.tag 2 (Encode.tag 0 Encode.zero))))
      (Shift.quoted b).symmEq)) (Truth.makeGap fact))

def fromGap {a b : Num} (same : Builds Δ (Encode.env Γ) ctx) (hit : Aux.gap a b ∈ Γ)
    (denied : Proof Δ (mem ctx (neg (joinCode 7 (val (num a)) (val (num b)))))) :
    let f := joinCode 7 (val (num a)) (val (num b))
    Proof Δ (returned log trees ctx ann refs cs f Calc.unit (atom w f Calc.unit)) :=
  numericAtom old guard (.inr rfl) denied
    (Truth.ofAtom (by decide) (Encode.tag 7 (Encode.join (Encode.ident _) (Encode.ident _)))
      (Truth.fromGap (current old guard) same hit))

def impossible {a : Num} {e : Aux.Equation} (same : Builds Δ (Encode.env Γ) ctx)
    (yes : (Tree.nonzero a e).check o m Γ = true) : Proof Δ R :=
  Library.Eval.impossible (Truth.equations (current old guard) same) yes

end Deep
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
