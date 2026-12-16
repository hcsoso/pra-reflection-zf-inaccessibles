import TimeTravelZF.TripAgreementProofTreeDepthLedgerSetInvoke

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

namespace TriggerDraw
open Support.Check.Origin (leftHole rightHole colHole insMatrix colMatrix)
open ObjectWalk.Scoped (Presentation)

def insPresentation (sc : Proof Δ (fitsAt d c)) :
    Presentation Δ (.unary .succ d) (insMatrix c) := by
  let ys : Fin 1 → Term n := Fin.cases c Fin.elim0
  have e := binaryComp (Δ := Δ) (formulaRename TriggerKeys.keepFirst) (.proj 0) (.zero 1) ys
    (.equation (.proj 0 ys)) (.equation (.zero ys))
  exact ⟨.binary (formulaRename TriggerKeys.keepFirst) c .zero,
    liveEq (mapTwo scopedZF (Raise.addBump d 1) (.refl _)) (Raise.scope ObjectWalk.Scoped.keepBound .zero sc),
    unaryComp TriggerKeys.embedCode _ ys e⟩

def insertedBindings (i : Term n)
    (sc : Proof Δ (fitsAt (.unary .succ (size (Env.obj w))) c))
    (live : Proof Δ (Store.live s (Env.extended false w i))) :
    let v := Env.obj (Env.extended false w i)
    Proof Δ (.conj (ObjectWalk.Joint.valid (leftHole c) (leftHole c) s v v)
      (ObjectWalk.Joint.valid (rightHole c) (rightHole c) s v v)) := by
  let d := size (Env.obj w)
  have len := (mapOne Lists.size (Proof.conjLeft (Env.extendEq (Δ := Δ) false w i))).eqTrans
    (sizeCons _ _)
  have M := insPresentation (liveEq (mapTwo scopedZF len.symmEq (.refl _)) sc)
  have A := ObjectWalk.Scoped.member (a := .one) (incBound (replaceBound len.symmEq (.refl _)
    (incBound (fitOfGap (zeroAdd (Δ := Δ) d)))))
  exact .conjIntro ((A.join M.neg).bind.check live)
    (ObjectWalk.Scoped.changeOrder ((A.join (M.join A.neg)).bind.check live))

def collectedBindings (i : Term n)
    (idx : Proof Δ (Inputs.inRange (Env.obj w) a))
    (sc : Proof Δ (fitsAt (.unary .succ (.unary .succ (size (Env.obj w)))) c))
    (live : Proof Δ (Store.live s (Env.extended false w i))) :
    let v := Env.obj (Env.extended false w i)
    Proof Δ (ObjectWalk.Joint.valid (colHole a c) (colHole a c) s v v) := by
  let d := size (Env.obj w)
  have len := (mapOne Lists.size (Proof.conjLeft (Env.extendEq (Δ := Δ) false w i))).eqTrans
    (sizeCons _ _)
  have A := ObjectWalk.Scoped.member (replaceBound (.refl _) (mapOne .succ (ObjectWalk.Relabel.plusTwo a).symmEq)
    (incBound (incBound idx)))
  have M := ObjectWalk.Scoped.matrix sc
  have I := ObjectWalk.Scoped.member (incBound (incBound (incBound (fitOfGap (zeroAdd (Δ := Δ) d)))))
  have P := (A.join (M.bind.join (I.join M).bind.neg)).bind
  have T : Presentation Δ (size (Env.obj (Env.extended false w i))) (colHole a c) :=
    ⟨P.code,liveEq (mapTwo scopedZF len.symmEq (.refl _)) P.scope,P.eq⟩
  exact T.check live

def frameObjects (w s c : Term n) (tag offset : Nat) :
    Proof Δ (.eq (Env.obj (frameAt w (count s) (Support.clock s) c tag offset))
      (Env.obj (Env.extended false w (plus (count s) (.numeral offset))))) :=
  (Proof.conjLeft (Env.saveEq _ _ _)).eqTrans (Proof.conjLeft (Env.extendEq false _ _)).symmEq

def makeCaller (eq : Proof Δ (.eq x y))
    (held : Proof Δ (Track.holds N p s log f y t r w (Env.obj w)))
    (same : Proof Δ (.eq (Env.obj w) (Env.obj v)))
    (num : Proof Δ (Cert.Vault.Correspondence.agreement w v f f))
    (walk : Proof Δ (ObjectWalk.Joint.valid f f s (Env.obj v) (Env.obj v))) :
    Proof Δ (caller N p s log f x t r w v) :=
  .conjIntro (.conjIntro (Mixed.changePayload eq (.conjLeft held)) (.conjRight held))
    (.conjIntro (Links.formulaEq (.refl _)) (.conjIntro num
      (.conjIntro (ObjectWalk.Pass.bindings same (.refl _) (.conjLeft walk))
        (ObjectWalk.Pass.bindings (mapTwo (Lists.transform (.proj 1)) same (.refl .one))
          (.refl _) (.conjRight walk)))))

end TriggerDraw
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
