import TimeTravelZF.TripAgreementProofTreeStoreClash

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
namespace Store
open Context (checks)
open Cert.Vault.Special
open Annotation (origin counter)
open Track.Batch
variable {ctx xs cs stack trees ms ann refs pc orig : Term n}
open Exit Reindex Lowering Placement Funding Annotation

def headRow {test : Program 2} (h : Proof Δ (aligned test s (push f ctx) (push x xs) (push z ms))) :
    Proof Δ (row test s f x z) :=
  Inputs.change (Env.first _ _) (Env.first _ _) (Env.first _ _)
    (Inputs.atRow h (replaceBound (sizeCons _ _).symmEq (.refl _) (incBound (fitOfGap (zeroAdd _)))))

def denialTag (f : Term n) : Proof Δ (Cert.terminalTag (neg f)) :=
  .conjIntro (.impIntro (.impElim (Anchor.distinct 8 9 (by decide))
    ((headEq _ _).symmEq.eqTrans assumeEq)))
    (.conjIntro
      (.impIntro (.impElim (Anchor.distinct 8 10 (by decide)) ((headEq _ _).symmEq.eqTrans assumeEq)))
      (.impIntro (.impElim (Anchor.distinct 8 11 (by decide)) ((headEq _ _).symmEq.eqTrans assumeEq))))

variable {driver : Program 4}

def atSourceCut (old : Funding.Ready Δ driver p i g s (cutCell f ctx l r) pc w xs)
    (left : Proof Δ (provesAt Library.rule l (push f ctx)))
    (live : Proof Δ (Env.live (count s) (Env.obj w)))
    (sc : Proof Δ (fitsAt (size (Env.obj w)) a)) (eq : Proof Δ (.eq f (rendered a)))
    (rows : Proof Δ (state ((source driver).budget p) p s log stack trees w ctx xs ann refs ms cs)) :
    let N := (source driver).budget p
    let t := token N s g pc w xs l
    let ref := Links.ref (size log) f ctx ann refs
    let next := Links.add N s g f ctx pc w xs l ann refs log
    let m := markIndex N s g
    let x := Travel.denial m (.unary .succ m) (Exit.branch pc w) xs
    let z := packet t ref (Env.obj w)
    Proof Δ (state N p (Exit.dst N s g) next (snoc stack ms) (snoc trees cs) w (push (neg f) ctx)
      (Exit.saved N s g (Exit.branch pc w) xs) (push t ann) (push ref refs)
      (push z ms) (push (node (header (neg f) x w z) .zero .zero) cs)) := by
  have pages := Pages.atSourceCut old left live sc eq (Proof.conjLeft rows)
  have data := Proof.conjRight rows
  have active := Proof.conjRight data
  have check := Proof.conjLeft active
  have link := Proof.conjRight active
  refine .conjIntro pages (.conjIntro (store g f pc l ann refs (.conjLeft data) check link)
    (.conjIntro (Context.add (Move.append _ (Move.draw (index s g) .one check)) ?_)
      (Context.linkedAdd link (packetEq _ _ _ _ _ _) _)))
  exact Context.useExact (leaf (headRow (.conjLeft (.conjRight pages))) (denialTag f))
end Store
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
