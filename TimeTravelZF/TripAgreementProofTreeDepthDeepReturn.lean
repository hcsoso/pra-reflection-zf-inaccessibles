import TimeTravelZF.TripAgreementProofTreeDepthDeepArchive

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

def state (log trees ctx xs cs : Term n) :=
  Formula.conj (Saved.valid log trees) (aligned ctx xs cs)

def start : Proof Δ (state .zero .zero .zero .zero .zero) :=
  .conjIntro (.conjIntro (.refl _) (Entries.nil _ _)) empty

def restrict (old : Proof Δ (state log trees ctx xs cs)) (sub : Proof Δ (Travel.sub h ctx)) :
    Proof Δ (state log trees h (Reindex.subset ctx h xs) (Reindex.subset ctx h cs)) :=
  .conjIntro (.conjLeft old) (keep (.conjRight old) sub)

def extend (old : Proof Δ (state log trees ctx xs cs)) (h : Proof Δ (ok c)) :
    Proof Δ (state log trees (push f ctx) (push x xs) (push c cs)) :=
  .conjIntro (.conjLeft old) (add (.conjRight old) h)

def leaf {q : Nat} (lt : q < 9) (h : Proof Δ (Truth.entry y (tagTerm q f) x)) :
    Proof Δ (ok (node (header (tagTerm q f) x y z) .zero .zero)) :=
  make _ _ (.conjIntro h (.conjIntro (inactive (by omega))
    (.conjIntro (inactive (by omega)) (inactive (by omega)))))

def cut (N s g f pc l w ann refs : Term n) (old : Proof Δ (state log trees ctx xs cs)) :
    let t := Annotation.token N s g pc w xs l
    let ref := Links.ref (size log) f ctx ann refs
    let next := Links.add N s g f ctx pc w xs l ann refs log
    let m := Exit.markIndex N s g
    let x := Travel.denial m (.unary .succ m) (Exit.branch pc w) xs
    let z := packet t ref (Env.obj w)
    Proof Δ (state next (snoc trees cs) (push (neg f) ctx) (Exit.saved N s g (Exit.branch pc w) xs)
      (push (node (header (neg f) x w z) .zero .zero) cs)) :=
  .conjIntro (Saved.append _ _ _ _ _ _ _ _ _ (.conjLeft old) (.conjRight old))
    (add (.conjRight old) (leaf (by decide) (Truth.denial _ _ _)))

def applyAt (receiver : Proof Δ (usable N p s log y (tagTerm 8 g) q b))
    (argument : Proof Δ (usable N p s log y g x c)) (h : Proof Δ (ok c)) :
    Proof Δ (ok (.binary Path.Copy.applyCode b c)) := by
  have eq := Proof.conjRight argument
  have D := Context.callerEnv (w := Context.owner c) (.conjIntro (Proof.conjLeft eq).symmEq
    (Proof.conjRight eq).symmEq) (Context.call receiver)
  have data := Proof.conjLeft argument
  exact (mapTwo (paramCourse step) (Path.Copy.applyEq b data) (.refl .zero)).eqTrans
    (receive data D h)

def invoke (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (guard : Proof Δ (state log trees ctx xs cs))
    (denied : Proof Δ (mem ctx (neg f))) (arg : Proof Δ (usable N p s log y f x c))
    (h : Proof Δ (ok c)) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    Proof Δ (state log trees (push (sourceF r) (Links.context r))
      (push (sent (origin t) x) (Annotation.deps t))
      (push (.binary Path.Copy.applyCode (pick ctx cs (neg f)) c) (Env.get trees (Links.number r)))) := by
  have rows := Proof.conjRight (Proof.conjLeft old)
  have caller := Track.fromPending (selectedCall rows denied)
  have site := (Track.read (Proof.conjLeft caller)).acc.index
  exact .conjIntro (.conjLeft guard) (add (Saved.fetch (.conjLeft guard) site)
    (applyAt (Context.select (Store.current old) denied) arg h))

def clash (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (guard : Proof Δ (state log trees ctx xs cs))
    (denied : Proof Δ (mem ctx (neg f))) (hit : Proof Δ (mem ctx f)) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    Proof Δ (state log trees (push (sourceF r) (Links.context r))
      (push (sent (origin t) (pick ctx xs f)) (Annotation.deps t))
      (push (Context.answer ctx cs f) (Env.get trees (Links.number r)))) :=
  invoke old guard denied (Context.select (Store.current old) hit) (select (.conjRight guard) hit)

end Deep
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
