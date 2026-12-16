import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealState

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

namespace Seal
open Support (clock)
variable {tape more : Term n}

namespace State
open Exit (neg)
variable (h₀ : Proof Δ (state labels tape s log trees ctx xs cs))
    (book : Proof Δ (Ledger.state labels s log trees ctx xs cs))
    (data : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (guard : Proof Δ (Guard.valid N p s log stack trees))
include h₀ book data guard

def cut (g f pc l : Term n) :
    let t := Annotation.token N s g pc w xs l
    let ref := Links.ref (size log) f ctx ann refs
    let log₁ := Links.add N s g f ctx pc w xs l ann refs log
    let m := Exit.markIndex N s g
    let x := Travel.denial m (.unary .succ m) (Exit.branch pc w) xs
    let z := packet t ref (Env.obj w)
    Proof Δ (state (Support.Check.Origin.next labels (.numeral 2)) (Support.Check.Origin.next tape (.numeral 2)) (Exit.dst N s g)
      log₁ (snoc trees cs) (push (neg f) ctx) (Exit.saved N s g (Exit.branch pc w) xs)
      (push (node (header (neg f) x w z) .zero .zero) cs)) := by
  have after := plain h₀ book guard (Anchor.index s g) (.numeral 2) (Store.current data)
  have lt := later _ _ _ _ (sync h₀) (sync after)
  refine .conjIntro (sync after) (.conjIntro
    (ArchiveCheck.append f (Exit.markIndex N s g) (Birth.fresh N (Exit.start N s g)) pc l w ann refs
      (saved after) (ArchiveCheck.reserve _ _ _) ?_)
    (Tree.add (active after) (Tree.leaf (by decide) (inactive (j := 1) (by decide)))))
  refine Keep.rows ?_ (blankRise labels (.numeral 2)) ?_ (blankRise tape (.numeral 2)) lt
    (Store.current data) (Stay.current (Ledger.State.sync book) (Ledger.State.boards book))
    (Ledger.State.active book) (active h₀)
  · rw [Cert.riseView,Cert.risePage]
    exact Stay.save _ _ _ _
  · rw [Cert.riseView,Cert.risePage]
    exact Track.Batch.savePage _ _ _ _
end State

namespace State
open Exit (neg)
open Cert (sent)
open Context (usable)
variable (h₀ : Proof Δ (state labels tape s log trees ctx xs cs))
    (book : Proof Δ (Ledger.state labels s log trees ctx xs cs))
    (data : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (guard : Proof Δ (Guard.valid N p s log stack trees))
include h₀ book data guard

def invoke (denied : Proof Δ (mem ctx (neg f))) (arg : Proof Δ (usable N p s log y f x c))
    (ok : Proof Δ (TreeCheck.ok labels s c)) (checked : Proof Δ (Tree.ok labels tape (size tape) s c)) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) c
    Proof Δ (state labels tape (Mixed.boardFor s t) log trees
      (push (sourceF r) (Links.context r)) (push (sent (origin t) x) (Annotation.deps t))
      (push out (Env.get trees (Links.number r)))) := by
  have rows := Proof.conjRight (Proof.conjLeft data)
  have caller := Track.fromPending (selectedCall rows denied)
  have site := (Track.read (Proof.conjLeft caller)).acc.index
  have A := Ledger.State.sync book
  have B := Ledger.State.boards book
  have C := Ledger.State.saved book
  exact .conjIntro ((sync h₀).eqTrans (mapOne Lists.size (pairFields.left _ _).symmEq))
    (.conjIntro (ArchiveCheck.trip _ _ _ _ _ _ A B guard C (saved h₀))
      (Tree.invoke data B A denied arg ok checked (Saved.fetch C site) (ArchiveCheck.fetch (saved h₀) site)))

def clash (denied : Proof Δ (mem ctx (neg f))) (hit : Proof Δ (mem ctx f)) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    Proof Δ (state labels tape (Mixed.boardFor s t) log trees
      (push (sourceF r) (Links.context r))
      (push (sent (origin t) (pick ctx xs f)) (Annotation.deps t))
      (push (Context.answer ctx cs f) (Env.get trees (Links.number r)))) :=
  invoke h₀ book data guard denied (Context.select (Store.current data) hit) (TreeCheck.select (Ledger.State.active book) hit)
    (Tree.select (active h₀) hit)

end State
end Seal
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
