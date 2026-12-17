import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullSix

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

namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}


variable (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (ok : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
include old ok

def numericAtom {j : Nat} (kind : j = 6 ∨ j = 7)
    (denied : Proof Δ (mem ctx (neg (tagTerm j f))))
    (arith : Proof Δ (Deep.returned log trees ctx ann refs cs (tagTerm j f) Calc.unit
      (atom w (tagTerm j f) Calc.unit))) :
    let t := pick ctx ann (neg (tagTerm j f))
    let r := pick ctx refs (neg (tagTerm j f))
    let result := Term.binary Path.Copy.applyCode (pick ctx cs (neg (tagTerm j f))) (atom w (tagTerm j f) Calc.unit)
    Proof Δ (completeAt labels tape N p s log stack trees t r Calc.unit result) := by
  exact finish ok old denied (Calc.plain (by omega))
    (TreeCheck.leaf (by omega) (TreeCheck.other (by omega) (by omega) (by omega) (by omega) (by omega)))
    (Inspect.leaf (by omega) (Atomic.other (by omega) (by omega) (by omega) (by omega)))
    (Geometry.leaf (by omega) (Geometry.other (by omega) (by omega) (by omega)))
    (LeftPlan.numericAtom old (.conjLeft ok) kind denied arith)

def numericWitness (k : Term n) (denied : Proof Δ (mem ctx (neg (tagTerm 11 (tagTerm 6 f)))))
    (arith : Proof Δ (Deep.returned log trees ctx ann refs cs (tagTerm 11 (tagTerm 6 f))
      (Calc.witness k) (Calc.tree w f k))) :
    let t := pick ctx ann (neg (tagTerm 11 (tagTerm 6 f)))
    let r := pick ctx refs (neg (tagTerm 11 (tagTerm 6 f)))
    let result := Term.binary Path.Copy.applyCode (pick ctx cs (neg (tagTerm 11 (tagTerm 6 f)))) (Calc.tree w f k)
    Proof Δ (completeAt labels tape N p s log stack trees t r (Calc.witness k) result) := by
  exact finish ok old denied (Calc.treeValid k)
    (TreeCheck.number (TreeCheck.leaf (by decide)
      (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide))))
    (Inspect.number (Inspect.leaf (by decide) (Atomic.other (by decide) (by decide) (by decide) (by decide))))
    (Geometry.number (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide))))
    (LeftPlan.numericWitness old (.conjLeft ok) k denied arith)

def rowEq {a b : Num} {e : Aux.Equation} (same : Builds Δ (Encode.env Γ) ctx)
    (yes : e.check Γ a b = true) (hit : Proof Δ (mem ctx (joinCode 5 (val (num a)) c)))
    (denied : Proof Δ (mem ctx (neg (joinCode 5 (val (num b)) c)))) :
    let arg := Exit.get ctx xs (joinCode 5 (val (num a)) c)
    let out := joinCode 5 (val (num b)) c
    let t := pick ctx ann (neg out)
    let r := pick ctx refs (neg out)
    let result := Term.binary Path.Copy.applyCode (pick ctx cs (neg out)) (atom w out arg)
    Proof Δ (completeAt labels tape N p s log stack trees t r arg result) := by
  have joint := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft ok))
  have top := Facts.lookupRow (c := a) old (Ledger.State.active (Joint.book joint)) hit
  have eq := Library.Eval.frameCalculation
    (Truth.equations (Deep.current old (Joint.sound joint)) same) yes
  have h := Subject.change (.refl _) (.refl _) eq top
  exact finish ok old denied (Calc.plain (by omega))
    (TreeCheck.leaf (by decide) (Facts.rowAt (a := b) (.refl _) h))
    (Inspect.leaf (by decide) (Atomic.ofRow (Atomic.row (Inspect.lookup old (.conjRight (Joint.guard joint)) hit))))
    (rowLeaf (Geometry.lookupRow old (Geometry.State.active (.conjRight (.conjRight ok))) hit))
    (LeftPlan.rowEq old (.conjLeft ok) same yes hit denied)

end Seal.Full
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
