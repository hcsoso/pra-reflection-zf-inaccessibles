import TimeTravelZF.TripAgreementProofTreeDepthLedgerPhysicalWrite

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

namespace Physical

def state (s log trees ctx xs cs : Term n) :=
  Formula.conj (Floyd.physical s)
    (.conj (PhysicalSaved.valid s log trees) (aligned s ctx xs cs))

def start (N : Term n) :
    Proof Δ (state (Anchor.initial N) .zero .zero .zero .zero .zero) :=
  .conjIntro (Floyd.Seed.physicalSeed N)
    (.conjIntro (.conjIntro (.refl _) (Entries.nil _ _)) (empty _))

namespace State
variable (h₀ : Proof Δ (state s log trees ctx xs cs))
include h₀

def board : Proof Δ (Floyd.physical s) := .conjLeft h₀
def saved : Proof Δ (PhysicalSaved.valid s log trees) := .conjLeft (.conjRight h₀)
def active : Proof Δ (aligned s ctx xs cs) := .conjRight (.conjRight h₀)

def restrict (sub : Proof Δ (Travel.sub g ctx)) :
    Proof Δ (state s log trees g (Reindex.subset ctx g xs) (Reindex.subset ctx g cs)) :=
  .conjIntro (board h₀) (.conjIntro (saved h₀) (keep (active h₀) sub))

def extend (h : Proof Δ (ok s c)) :
    Proof Δ (state s log trees (push f ctx) (push x xs) (push c cs)) :=
  .conjIntro (board h₀) (.conjIntro (saved h₀) (add (active h₀) h))

def advance (x k : Term n)
    (guard : Proof Δ (Guard.valid N p s log stack trees))
    (old : Proof Δ (Context.checks N p s log w ctx xs cs)) :
    Proof Δ (state (output N s x (.unary .succ k)) log trees ctx xs cs) :=
  .conjIntro (Floyd.drawPhysical _ _ _ _)
    (.conjIntro (PhysicalSaved.evolve _ guard (saved h₀))
      (PhysicalRows.draw _ _ old (active h₀)))

end State

namespace State
open Exit (neg)
variable (h₀ : Proof Δ (state s log trees ctx xs cs))
    (data : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (guard : Proof Δ (Guard.valid N p s log stack trees))
include h₀ data guard

def cut (g f pc l : Term n) :
    let t := Annotation.token N s g pc w xs l
    let ref := Links.ref (size log) f ctx ann refs
    let log₁ := Links.add N s g f ctx pc w xs l ann refs log
    let m := Exit.markIndex N s g
    let x := Travel.denial m (.unary .succ m) (Exit.branch pc w) xs
    let z := packet t ref (Env.obj w)
    Proof Δ (state (Exit.dst N s g)
      log₁ (snoc trees cs) (push (neg f) ctx) (Exit.saved N s g (Exit.branch pc w) xs)
      (push (node (header (neg f) x w z) .zero .zero) cs)) := by
  have after := advance h₀ (Anchor.index s g) .one guard (Store.current data)
  have archive := PhysicalRows.save g (Store.current data) (active h₀)
  exact .conjIntro (board after) (.conjIntro
    (PhysicalSaved.append f (Exit.markIndex N s g) (Birth.fresh N (Exit.start N s g)) pc l w ann refs
      (saved after) archive)
    (Physical.add (active after) (Physical.leaf (by decide)
      (Physical.other (by decide) (by decide) (by decide)))))
end State

namespace State
open Exit (neg)
open Cert (sent)
open Context (usable)
variable (h₀ : Proof Δ (state s log trees ctx xs cs))
    (data : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (guard : Proof Δ (Guard.valid N p s log stack trees))
    (colors : Proof Δ (Color.Checked.state s))
include h₀ data guard colors

def invoke (denied : Proof Δ (mem ctx (neg f))) (arg : Proof Δ (usable N p s log y f x c))
    (ok : Proof Δ (Physical.ok s c)) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) c
    Proof Δ (state (Mixed.boardFor s t) log trees
      (push (sourceF r) (Links.context r)) (push (sent (origin t) x) (Annotation.deps t))
      (push out (Env.get trees (Links.number r)))) := by
  have rows := Proof.conjRight (Proof.conjLeft data)
  have caller := Track.fromPending (selectedCall rows denied)
  have site := (Track.read (Proof.conjLeft caller)).acc.index
  exact .conjIntro (Floyd.tripPhysical _ _ _ _ _ _ _)
    (.conjIntro (PhysicalSaved.evolve _ guard (saved h₀))
      (Physical.invoke data colors denied arg ok (PhysicalSaved.fetch (saved h₀) site)))

def clash (denied : Proof Δ (mem ctx (neg f))) (hit : Proof Δ (mem ctx f)) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    Proof Δ (state (Mixed.boardFor s t) log trees
      (push (sourceF r) (Links.context r))
      (push (sent (origin t) (pick ctx xs f)) (Annotation.deps t))
      (push (Context.answer ctx cs f) (Env.get trees (Links.number r)))) :=
  invoke h₀ data guard colors denied (Context.select (Store.current data) hit) (Physical.select (active h₀) hit)
end State
end Physical
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
