import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumOriginal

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

namespace Minimum

def premiseAt (store : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (checks : Proof Δ (Ledger.checks labels N p s log stack trees ctx xs cs))
    (hit : Proof Δ (mem ctx f)) :
    Proof Δ (checked labels N p s log w f (pick ctx xs f) (Reframe.run w (pick ctx cs f))) := by
  have usable := Context.select (Store.current store) hit
  have prior := Proof.conjLeft usable
  exact .conjIntro (Reframe.exactFrame usable)
    (.conjIntro (Depth.Rebind.preserve prior (Inspect.select (.conjRight (Joint.guard checks)) hit))
      (.conjIntro (Deep.reframe w prior (Deep.select (.conjRight (Joint.sound checks)) hit))
        (Rebind.preserve prior (TreeCheck.select (State.active (Joint.book checks)) hit))))

def invoked (labels N p s log stack trees ctx ann refs cs f x c : Term n) :=
  let t := pick ctx ann (neg f)
  let r := pick ctx refs (neg f)
  let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) c
  Formula.conj (Store.returned N p s log stack trees (Context.resume t) t r x out)
    (together labels N p s log stack trees ctx ann refs cs f x c)

def invokeChecked (store : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (checks : Proof Δ (Ledger.checks labels N p s log stack trees ctx xs cs))
    (denied : Proof Δ (mem ctx (neg f)))
    (h : Proof Δ (checked labels N p s log w f x c)) :
    Proof Δ (invoked labels N p s log stack trees ctx ann refs cs f x c) := by
  have arg := Context.useExact (Proof.conjLeft h)
  have safe := Proof.conjRight h
  have tail := Proof.conjRight safe
  exact .conjIntro (Store.invoke store denied arg) (Joint.invoke checks store denied arg
    (.conjLeft safe) (.conjLeft tail) (.conjRight tail))

namespace Build

def initialReturn (A : F) (t : Num) (labels N p s x log stack trees w ctx xs ann refs cs : Term n) :=
  let k := Truth.value w t
  let b := mid N s x (lengthTwo k)
  let d := pick ctx xs (neg (goal A))
  let c := pick ctx cs (neg (goal A))
  let z := generation A N s x k d w c log stack trees
  let f := val (form (A.instN t))
  let y := pick ctx xs f
  let no := recordAt d (count b) w k
  let arg := argument k y no
  let yesTree := NumericLift.rebuild A (frame w k) y (Reframe.run w (pick ctx cs f))
  let noTree := recovered A w k no (proofs z)
  let tree := offerTree A w k y no yesTree noTree
  Formula.conj (.eq (.ternary ReturnPlan.selectPlan
    (stackAt d (count b) w (.unary .succ k)) k y) (pair d arg))
    (invoked (Support.Check.Origin.next labels (lengthTwo k)) N p (post N s x k)
      (book z) (savedPackets z) (savedProofs z) ctx ann refs cs (goal A) arg tree)

/-- Use the premise in the original context and the final denial in the
new stack. The same log supports both, including the actual invocation. -/
def invokeFirst (A : F) (t : Num) (x : Term n)
    (budget : Proof Δ (funds A N s w))
    (store : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (checks : Proof Δ (Ledger.checks labels N p s log stack trees ctx xs cs))
    (denied : Proof Δ (mem ctx (neg (goal A))))
    (hit : Proof Δ (mem ctx (val (form (A.instN t))))) :
    Proof Δ (initialReturn A t labels N p s x log stack trees w ctx xs ann refs cs) := by
  let k := Truth.value w t
  have old := original A x k budget store checks denied
  have stackRows := Store.current (Proof.conjLeft (build A x k budget store checks denied))
  have yes := premiseAt (Proof.conjLeft old) (Proof.conjRight old) hit
  have h := offerFromStack A t yes stackRows
  exact .conjIntro (.conjLeft h)
    (invokeChecked (.conjLeft old) (.conjRight old) denied (.conjRight h))

end Build
end Minimum

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
