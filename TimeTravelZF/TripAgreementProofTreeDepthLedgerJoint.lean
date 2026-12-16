import TimeTravelZF.TripAgreementProofTreeDepthLedgerGiftReturn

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

def checks (labels N p s log stack trees ctx xs cs : Term n) :=
  Formula.conj (Guard.state N p s log stack trees ctx xs cs)
    (.conj (Deep.state log trees ctx xs cs) (state labels s log trees ctx xs cs))

def initial (N p : Term n) :
    Proof Δ (checks seedLabels N p (Anchor.initial N) .zero .zero .zero .zero .zero .zero) :=
  .conjIntro (Guard.start _ _ _) (.conjIntro Deep.start (start N))

namespace Joint
variable (h₀ : Proof Δ (checks labels N p s log stack trees ctx xs cs))
include h₀

def guard : Proof Δ (Guard.state N p s log stack trees ctx xs cs) := .conjLeft h₀
def sound : Proof Δ (Deep.state log trees ctx xs cs) := .conjLeft (.conjRight h₀)
def book : Proof Δ (state labels s log trees ctx xs cs) := .conjRight (.conjRight h₀)
def diag : Diagonal Δ s := Color.Checked.read (.conjRight (State.boards (book h₀)))

def restrict (sub : Proof Δ (Travel.sub h ctx)) :
    Proof Δ (checks labels N p s log stack trees h (Reindex.subset ctx h xs) (Reindex.subset ctx h cs)) :=
  .conjIntro (Guard.restrict (guard h₀) sub)
    (.conjIntro (Deep.restrict (sound h₀) sub) (State.restrict (book h₀) sub))

def advance (x k : Term n) (rows : Proof Δ (Context.checks N p s log w ctx xs cs)) :
    Proof Δ (checks (Support.Check.Origin.next labels k) N p (output N s x k)
      log stack trees ctx xs cs) :=
  .conjIntro (Guard.advance x k (guard h₀) rows)
    (.conjIntro (sound h₀) (State.plain (book h₀) x k (.conjLeft (guard h₀)) rows))

variable (data : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
include data

def cut (g f pc l : Term n) :
    let t := Annotation.token N s g pc w xs l
    let ref := Links.ref (size log) f ctx ann refs
    let log₁ := Links.add N s g f ctx pc w xs l ann refs log
    let m := Exit.markIndex N s g
    let x := Travel.denial m (.unary .succ m) (Exit.branch pc w) xs
    let z := packet t ref (Env.obj w)
    Proof Δ (checks (Support.Check.Origin.next labels (.numeral 2)) N p (Exit.dst N s g)
      log₁ (snoc stack ms) (snoc trees cs) (push (neg f) ctx) (Exit.saved N s g (Exit.branch pc w) xs)
      (push (node (header (neg f) x w z) .zero .zero) cs)) :=
  .conjIntro (Guard.cut g f pc l data (guard h₀))
    (.conjIntro (Deep.cut N s g f pc l w ann refs (sound h₀))
      (State.cut (book h₀) data (.conjLeft (guard h₀)) g f pc l))

def invoke (denied : Proof Δ (mem ctx (neg f))) (arg : Proof Δ (Context.usable N p s log w f x c))
    (safe : Proof Δ (Inspect.ok s c)) (arith : Proof Δ (Deep.ok c))
    (seen : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (together labels N p s log stack trees ctx ann refs cs f x c) :=
  .conjIntro (Guard.invoke data (guard h₀) denied arg safe)
    (.conjIntro (Deep.invoke data (sound h₀) denied arg arith)
      (State.invoke (book h₀) data (.conjLeft (guard h₀)) denied arg seen))

def clash (denied : Proof Δ (mem ctx (neg f))) (hit : Proof Δ (mem ctx f)) :
    Proof Δ (together labels N p s log stack trees ctx ann refs cs f (pick ctx xs f) (pick ctx cs f)) :=
  .conjIntro (Guard.clash data (guard h₀) denied hit)
    (.conjIntro (Deep.clash data (sound h₀) denied hit)
      (State.clash (book h₀) data (.conjLeft (guard h₀)) denied hit))
end Joint

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
