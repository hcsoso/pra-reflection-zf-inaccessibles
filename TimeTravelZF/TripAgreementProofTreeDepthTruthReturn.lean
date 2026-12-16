import TimeTravelZF.TripAgreementProofTreeDepthTruthArchive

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

namespace Truth
open Library.Partial.Walk (code opened)
open Cert.Vault.Correspondence (agreement)

def state (log w ctx xs : Term n) :=
  Formula.conj (ArchiveCheck.all log) (checked w ctx xs xs)

def start (w : Term n) : Proof Δ (state .zero w .zero .zero) :=
  .conjIntro (Entries.nil _ _) (empty _)

def keep (h : Proof Δ (state log w ctx xs)) (sub : Proof Δ (Travel.sub g ctx)) :
    Proof Δ (state log w g (Reindex.subset ctx g xs)) :=
  .conjIntro (.conjLeft h) (restrict (.conjRight h) sub)

def denial (w f x : Term n) : Proof Δ (entry w (neg f) x) :=
  .conjIntro (change (Cert.Vault.Dynamic.negative true f (Env.nums w)).symmEq
    (.conjIntro (inactive (by decide)) (inactive (by decide)))) (inactive (by decide))

def cut (N s g f pc l ann refs : Term n) (h : Proof Δ (state log w ctx xs)) :
    Proof Δ (state (Links.add N s g f ctx pc w xs l ann refs log) w (push (neg f) ctx)
      (Exit.saved N s g (Exit.branch pc w) xs)) :=
  .conjIntro (ArchiveCheck.append (size log) f (markIndex N s g) (Birth.fresh N (Exit.start N s g))
    pc l (Exit.page N s g) ann refs (.conjLeft h) (.conjRight h))
    (add (.conjRight h) (denial _ _ _))

def invoke (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (h : Proof Δ (state log w ctx xs))
    (denied : Proof Δ (mem ctx (neg f))) (arg : Proof Δ (Context.usable N p s log w f x c))
    (good : Proof Δ (entry w f x)) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    Proof Δ (state log (Mixed.frameFor t) (push (sourceF r) (Links.context r))
      (shifted x (origin t) (Annotation.deps t))) := by
  have call := Track.fromPending (selectedCall (Proof.conjRight (Proof.conjLeft old)) denied)
  have site := (Track.read (Proof.conjLeft call)).acc.index
  have saved := ArchiveCheck.fetch (Proof.conjLeft h) site
  have head := receive (Proof.conjLeft arg) call good
  exact .conjIntro (.conjLeft h) (move (numbers _ _ _).symmEq (add saved head))

def clash (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (h : Proof Δ (state log w ctx xs))
    (denied : Proof Δ (mem ctx (neg f))) (hit : Proof Δ (mem ctx f)) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    Proof Δ (state log (Mixed.frameFor t) (push (sourceF r) (Links.context r))
      (shifted (pick ctx xs f) (origin t) (Annotation.deps t))) :=
  invoke old h denied (Context.select (Store.current old) hit) (select (.conjRight h) hit)
end Truth
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
