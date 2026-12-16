import TimeTravelZF.TripAgreementProofTreeDepthDeepGraph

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

def belowEntry {a : Num}
    (lt : Proof Δ (Internal.lower (Truth.value w a) (.unary .succ k))) :
    Proof Δ (Truth.entry (Env.extended true w k) (Row.below (val (num a))) Calc.unit) := by
  have head := (Library.Eval.frameEq (Δ := Δ) (Env.extended true w k) (.var 0)).eqTrans
    (Library.Eval.readHead w k)
  have bound := replaceBound (Truth.shiftValue w k a).symmEq (mapOne .succ head.symmEq) lt
  exact Truth.ofAtom (by decide)
    (Encode.tag 7 (Encode.join (Encode.tag 0 Encode.zero) (Shift.quoted a).symmEq))
    (Truth.less (a := .var 0) (b := subTerm nextVar a) bound)

def readDown {a : Num} (b : Term n)
    (lt : Proof Δ (Internal.lower (Truth.value w a) (.unary .succ (Row.level x)))) :
    Proof Δ (ok (Row.downTree w b (val (num a)) x)) := by
  refine witnessTree (leftField 4 _ _) ?_ (combine (leaf (by decide) (belowEntry lt)) rowLeaf)
  exact Truth.change (Cert.Vault.Dynamic.conjunction true _ _ _).symmEq
    (.conjIntro (inactive (by decide)) (inactive (by decide)))

variable (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (guard : Proof Δ (state log trees ctx xs cs))
include old guard

def graph {j : Nat} (small : j < 5) (arg : Term n)
    (denied : Proof Δ (mem ctx (neg (tagTerm j f)))) :
    Proof Δ (returned log trees ctx ann refs cs (tagTerm j f) arg (atom y (tagTerm j f) arg)) :=
  invoke old guard denied (atomValid small) (graphLeaf small)

def rowEq (arg : Term n) (denied : Proof Δ (mem ctx (neg (tagTerm 5 f)))) :
    Proof Δ (returned log trees ctx ann refs cs (tagTerm 5 f) arg (atom y (tagTerm 5 f) arg)) :=
  invoke old guard denied (Calc.plain (by decide)) rowLeaf

def bankMember (x : Term n) (denied : Proof Δ (mem ctx (neg (tagTerm 11 (Row.atZero b))))) :
    Proof Δ (returned log trees ctx ann refs cs (tagTerm 11 (Row.atZero b))
      (.unary (rowValue false) x) (Row.bankTree y b x)) :=
  invoke old guard denied (Row.bankValid _) (readBank _ _ _)

def rowDown {c : Num}
    (lt : Proof Δ (Internal.lower (Truth.value y c) (.unary .succ (Row.level x))))
    (denied : Proof Δ (mem ctx (neg (tagTerm 11 (joinCode 9 (Row.below (val (num c))) (Row.atZero b)))))) :
    Proof Δ (returned log trees ctx ann refs cs
      (tagTerm 11 (joinCode 9 (Row.below (val (num c))) (Row.atZero b)))
      (.unary (rowValue true) x) (Row.downTree y b (val (num c)) x)) :=
  invoke old guard denied (Row.downValid _) (readDown _ lt)

end Deep
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
