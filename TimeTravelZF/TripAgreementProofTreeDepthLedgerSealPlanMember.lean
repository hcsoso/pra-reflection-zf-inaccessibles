import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanRun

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
namespace Seal.LeftPlan
open Support.Check (rep)
open Support.Check.Scope (bodyOf)
open Support.Check.Origin (insMatrix leftHole Side)
open Annotation (origin)
variable {arg out tape bound e : Term n}

open Cert (sent)
def atHead (labels tape s log trees t r arg out : Term n) :=
  Seal.state labels tape (Mixed.boardFor s t) log trees (push (sourceF r) (Links.context r))
    (Funding.shifted arg (origin t) (Annotation.deps t)) (push out (Env.get trees (Links.number r)))

def headTree (ok : Proof Δ (atHead labels tape s log trees t r arg out)) :
    Proof Δ (Tree.ok labels tape (size tape) (Mixed.boardFor s t) out) :=
  (Tree.testEq _ _ _ _ _ _ _).symmEq.eqTrans (Minimum.Reply.front (Seal.State.active ok))

def atRep (D : Side Δ N s labels f t r (leftHole (bodyOf (Annotation.frame t)))) :
    let w := Annotation.frame t
    Proof Δ (tagged labels (Mixed.boardFor s t) (rep w)
      (Support.Check.Origin.label (bodyOf w) (Support.Check.Scope.argsOf w))) := by
  have now := Inputs.value D.reply.page.dots.now
  have stamp := (mapOne .leftCode (mapOne .rightCode now)).eqTrans (Match.stampAt _ _ _)
  exact .conjIntro ((mapOne .leftCode now).eqTrans (pairFields.left _ _))
    ((mapTwo Lists.lookup (.refl _) stamp).eqTrans D.entry)

def endpoints (x : Term n) (zero : Proof Δ (.eq (Annotation.left t) .zero))
    (eq : Proof Δ (Context.equalEnv (Mixed.frameFor t) (Context.owner out))) :
    let w := envOf out x
    let a := joinCode 1 .zero .one
    Proof Δ (.conj (.eq (Facts.pt w (lhs a)) (lhs x))
      (.eq (Facts.pt w (rhs a)) (rep (Annotation.frame t)))) := by
  have ex := Proof.conjLeft (Env.extendEq (Δ := Δ) false (Context.owner out) (lhs x))
  have frame : Proof Δ (.eq (Mixed.frameFor t) (Annotation.frame t)) := Mixed.selectZero _ _ zero
  have obj := (Proof.conjLeft eq).symmEq.eqTrans (mapOne .leftCode (mapOne bindings frame))
  refine .conjIntro ((mapTwo getDefault ex (leftField 1 .zero .one)).eqTrans (Env.first _ _)) ?_
  exact (mapTwo getDefault ex (rightField 1 .zero .one)).eqTrans
    ((Env.next _ _ _).eqTrans ((Env.readMap obj _).eqTrans (Row.headSlot _)))

def recover (D : Side Δ N s labels f t r (leftHole (bodyOf (Annotation.frame t))))
    (zero : Proof Δ (.eq (Annotation.left t) .zero))
    (back : Proof Δ (Store.returned N p s log stack trees (Mixed.frameFor t) t r arg out))
    (h : Proof Δ (SetLog.atReturn labels N p s log stack trees t r arg out))
    (ok : Proof Δ (atHead labels tape s log trees t r arg out)) :
    let x := sent (origin t) arg
    Proof Δ (check (Mixed.boardFor s t) tape (size tape) (lhs x)
      (rep (Annotation.frame t)) (sealOf x)) := by
  have root := SetLog.incoming back h D.reply.source
  have tree := Proof.conjLeft (Proof.conjLeft (Proof.conjRight root))
  have obj := Proof.conjRight (Proof.conjRight (ProofTree.object tree))
  have memberOk := Proof.conjLeft (Tree.split obj (Tree.unpackObject tree (headTree ok)))
  have memberTree := ProofTree.relabel (.refl _) (pairFields.left _ _) (.refl _)
    (Proof.conjLeft (Proof.conjRight (ProofTree.split obj)))
  have ends := endpoints (sent (origin t) arg) zero (Proof.conjLeft root)
  have tag := moveTag (reflex _ (Proof.conjRight ends).symmEq) (atRep D)
  exact Seal.reindex (.conjLeft ends) (.conjRight ends) (.refl _)
    (Tree.insertionRead memberTree memberOk tag)

def runAt (back : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (tag : Proof Δ (SetLog.tag t 3))
    (boundOk : Proof Δ (Match.valid labels tape ((source driver).budget p)))
    (selected : Proof Δ (SetLog.applies (Links.target t r)))
    (lengths : Proof Δ (WidthCheck.valid (Mixed.boardFor s t)))
    (old : Proof Δ (Records.valid labels tape ((source driver).budget p) p (Mixed.boardFor s t) log))
    (h : Proof Δ (SetLog.atReturn labels ((source driver).budget p) p s log stack trees t r arg out))
    (ok : Proof Δ (atHead labels tape s log trees t r arg out)) :
    let N := (source driver).budget p
    let x := sent (origin t) arg
    let e := sealOf x
    let a := note N s t tape x out
    let h := push (Match.leftMove (rep (Annotation.frame t)) e) (Mixed.traceFor g t)
    Synced Δ driver p (.unary .succ (.unary .succ i)) (Mixed.traceFor h a)
      (Mixed.boardFor (dst N s t tape x) a)
      (Exit.next (tableAt p) (Mixed.frameFor a) (Annotation.deps a)
        (Records.savedArg e) (origin a)) := by
  have row := SetLog.fetch (Proof.conjLeft (Proof.conjRight h)) (Proof.conjLeft h) back.zero selected
  have D := row.left tag
  have board := Ledger.State.boards (Joint.book (Proof.conjLeft (Proof.conjRight (Proof.conjRight h))))
  have guard := recover D back.zero back.back.data h ok
  exact run back tag boundOk board D lengths old guard (SetLog.receive back.back.data h D.reply.source)

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
