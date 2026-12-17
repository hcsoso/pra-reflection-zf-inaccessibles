import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackPending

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

open Seal.Back (replayGate)
open Seal.Back.Uniform (Candidates Outputs emitRun emitReturn accepts)

namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

def keepOutputs (clr : Proof Δ (Clear.state s log)) (old : Running Δ driver replayGate p i g s (unaryCell 1 h ctx l) ctx pc w xs
    log stack trees ann refs ms cs)
    (ok : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (sub : Proof Δ (Travel.sub h ctx)) (child : Proof Δ (Depth.ready l h w)) : Outputs Δ driver p i :=
  emitRun (old.keep sub child) (Clear.draw _ _ _ clr (Funding.enough old.run.funds.localBound))
    (draw (Anchor.index s g) .zero (restrict ok sub)
    (Store.current (Store.atRestriction old.data sub)))

end Seal.Full

namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

def cutOutputs (clr : Proof Δ (Clear.state s log)) (old : Running Δ driver replayGate p i g s (cutCell f ctx l r) ctx pc w xs
    log stack trees ann refs ms cs)
    (check : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (left : Proof Δ (Depth.ready l (push f ctx) w))
    (right : Proof Δ (Depth.ready r (push (neg f) ctx) w))
    (obj : Proof Δ (ObjectWalk.Joint.valid f f (Exit.dst ((source driver).budget p) s g)
      (Env.obj w) (Env.obj w))) : Outputs Δ driver p i := by
  have A := Proof.conjLeft (Proof.conjLeft check)
  have B := Proof.conjRight A
  have C := Proof.conjRight (Proof.conjLeft check)
  have J := Proof.conjLeft A
  have G := Proof.conjLeft (Joint.guard J)
  have geo := Geometry.State.cut (.conjRight (.conjRight check)) (Joint.book J) old.data G g f pc l
  refine emitRun (old.right left right obj)
    (Clear.cut _ _ _ _ _ _ clr (Funding.enough old.run.funds.localBound))
    (.conjIntro (.conjIntro (.conjIntro (Joint.cut J old.data g f pc l)
    (.conjIntro (Physical.State.cut (.conjLeft B) old.data G g f pc l)
      (SetLog.cut g pc w xs ann refs (.conjRight B) (Depth.forget left)))) (.conjIntro
        (Seal.State.cut (.conjLeft C) (Joint.book J) old.data G g f pc l) ?_)) (.conjIntro (advanceTape _ (blankRise _ _) check) geo))
  exact LeftPlan.Pages.append (LeftPlan.Pages.plain (.conjRight C) (Anchor.index s g) (.numeral 2)) _

def quotedCutOutputs (clr : Proof Δ (Clear.state s log)) (A : F) (u v : Aux.Tree) (lt : idx < 13)
    (h : Reach (startAt idx) path ⟨.cut A u v,o,m,Γ⟩)
    (ok : (Aux.Tree.cut A u v).check o m Γ = true)
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral o)))
    (eq : Proof Δ (.eq x (Library.address (idx,path))))
    (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (check : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs)) : Outputs Δ driver p i := by
  simp only [Aux.Tree.check,Bool.and_eq_true] at ok
  have e := eq.eqTrans (exactAddress h)
  have same := ((ctxMap e).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have ea := Encode.ident (Δ := Δ) (form A)
  have shape := Encode.two ea same (Encode.ident (Source.Quote.addr u (A :: Γ)))
    (Encode.ident (Source.Quote.addr v (A.neg :: Γ)))
  have curr := old.change (e.eqTrans shape)
  exact cutOutputs clr curr check
    (Depth.change (.refl _) (Encode.cons ea same) (.refl _) (atPath lt (h.append (.left .here)) bound))
    (Depth.change (.refl _) (Encode.cons (Encode.tag 8 ea) same) (.refl _)
      (atPath lt (h.append (.right .here)) bound))
    (Depth.reflexive A (of_decide_eq_true ok.1.1).1 bound (cutBindings _ g old.early))

def quotedKeepOutputs (clr : Proof Δ (Clear.state s log)) (H : Ctx) (u : Aux.Tree) (lt : idx < 13)
    (h : Reach (startAt idx) path ⟨.keep H u,o,m,Γ⟩)
    (ok : (Aux.Tree.keep H u).check o m Γ = true)
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral o)))
    (eq : Proof Δ (.eq x (Library.address (idx,path))))
    (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (check : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs)) : Outputs Δ driver p i := by
  simp only [Aux.Tree.check,Bool.and_eq_true,selectable_iff] at ok
  have e := eq.eqTrans (exactAddress h)
  have same := ((ctxMap e).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have shape := Encode.one 1 (Encode.ident (Encode.env H)) same (Encode.ident (Source.Quote.addr u H))
  exact keepOutputs clr (old.change (e.eqTrans shape)) check (Library.Encode.subset H ok.1 same)
    (atPath lt (h.append (.keep .here)) bound)

end Seal.Full

namespace DynamicRows
open Cert.Retype (atPosition original)
variable {op : Program 2} {arg : Term n}

variable {tape : Term n}

def enterOutputs (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (width : Proof Δ (WidthScan.valid x (size (Env.obj w))))
    (clr : Proof Δ (Seal.Clear.state s log))
    (check : Proof Δ (Seal.Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (en : Proof Δ (enabled witnessRule Replace.scanner x ctx))
    (moves : Moves Δ op arg labels tape ((source driver).budget p) p s log w
      (lhs (Cert.Vault.witnessValue ctx xs (argument x))) ctx xs cs) : Outputs Δ driver p i := by
  have facts := Cert.Vault.witnessFacts en
  have shape := Proof.conjLeft facts
  have hit := memberBridge (Proof.conjLeft (Proof.conjRight facts))
  have child := Proof.conjRight (Proof.conjRight facts)
  let a := lhs (Cert.Vault.witnessValue ctx xs (argument x))
  have len := (mapOne Lists.size (Proof.conjLeft (Env.extendEq (Δ := Δ) false w a))).eqTrans
    (sizeCons _ _)
  have pass := WidthScan.witnessPart (WidthScan.change shape (.refl _) width)
  have ready := Depth.ordinary (Env.extended false w a) child
    (WidthScan.change (.refl _) len.symmEq pass)
  have edge := Proof.conjLeft (Proof.conjRight (Reframe.openObject (Store.lookup old.data hit)))
  exact emitRun ⟨Cert.Vault.witnessReady (old.run.change shape),ready,old.sites,old.past,
      witness g old.data hit moves.rows,
      Store.liveDraw _ (Anchor.index s g) .one (Store.liveObject old.live edge),
      outputBase _ (Anchor.index s g) .one (Env.objectLive old.early (.conjLeft edge))⟩
    (Seal.Clear.draw _ _ _ clr (Funding.enough old.run.funds.localBound))
    (openObject g old.data check hit moves)

end DynamicRows

namespace DynamicRows
open Cert.Retype (atPosition original)
variable {op : Program 2} {arg : Term n}

open Seal
variable {tape : Term n}


def receiveOutputs (old : Running Δ driver replayGate p i g s (unaryCell 7 (pair f b) ctx l) ctx pc w xs
      log stack trees ann refs ms cs)
    (clr : Proof Δ (Clear.archive log))
    (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (inside : Proof Δ (inRange (Env.obj w) b))
    (denied : Proof Δ (mem ctx (neg (tagTerm 10 f))))
    (body : Body Δ labels tape ((source driver).budget p) p s log
      (Env.extended false w (.binary objectAt w b)) f (Exit.get ctx xs (Exit.premise l)) c) : Outputs Δ driver p i := by
  have e := (Env.objectEq (Δ := Δ) w b).symmEq
  have self := Occurrence.transport e e (Rows.recovered old.live inside)
  have send := Context.useExact (packObject .zero .zero self body.proof)
  have path := Store.route (Proof.conjLeft old.sites) old.data denied
  have back := Store.land old.data denied path
    (Cert.Vault.Special.instanceAt old.run.site.sync path.sel path.ret path.jump)
    (Store.invoke old.data denied send)
  exact Full.dispatchOutputs clr (old.arrive denied back)
    (Full.applyAt check old.data denied send (Inspect.object body.safe)
      (Deep.object body.arithmetic) (TreeCheck.object body.book) (Physical.object body.physical)
      (Seal.Tree.object body.stamp) (Geometry.object body.geometry))

def instantiateOutputs (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (width : Proof Δ (WidthScan.valid x (size (Env.obj w))))
    (clr : Proof Δ (Clear.archive log))
    (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (en : Proof Δ (enabled Inst.rule Replace.scanner x ctx))
    (rebuild : let f := fst (argument x)
               let b := snd (argument x)
               let z := Exit.premise (lhs x)
               Proof Δ (inRange (Env.obj w) b) → Proof Δ (mem ctx z) →
               Proof Δ (.eq z (Inst.result f b)) →
               Σ c : Term n, Body Δ labels tape ((source driver).budget p) p s log
                 (Env.extended false w (.binary objectAt w b)) f (Exit.get ctx xs z) c) : Outputs Δ driver p i := by
  have info := Cert.Vault.instFacts en
  have shape := Proof.conjLeft info
  have slots := WidthScan.instanceAtPart (WidthScan.change shape (.refl _) width)
  have inside := replaceBound (.refl _) (mapOne .succ (pairFields.right _ _)) slots
  have rest := Proof.conjRight info
  have prem := Proof.conjRight rest
  obtain ⟨_,body⟩ := rebuild inside (.conjLeft prem) (.conjRight prem)
  exact receiveOutputs (old.change shape) clr check inside (.conjLeft rest) body

end DynamicRows

namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

open Support.Check.Origin (leftHole rightHole colHole insertionTape collectionTape)
open TriggerDraw
open SetLog (withSets)

open SetLog (insertionSites collectionSites)

def dispatchInsertOutputs (clr : Proof Δ (Clear.archive log)) (old : Running Δ driver replayGate p j g s
      (Funding.terminal 18 (pair i (pair b c)) ctx) ctx pc w xs log stack trees ann refs ms cs)
    (full : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (sc : Proof Δ (fitsAt (.unary .succ (size (Env.obj w))) c))
    (roof : Proof Δ (mem ctx (tagTerm 3 b))) (order : Proof Δ (mem ctx (joinCode 2 i b)))
    (denied : Proof Δ (mem ctx (neg (insertTarget i b c)))) : Outputs Δ driver p j := by
  let x := Facts.pt w i
  let y := Anchor.index s g
  have ready := Proof.conjLeft (Proof.conjLeft full)
  have joint := Proof.conjLeft ready
  have phys := Proof.conjLeft (Proof.conjRight ready)
  have archive := Proof.conjRight (Proof.conjRight ready)
  have charge := payment (Proof.conjLeft old.sites) old.data denied
  have first := Physical.above old.data (Physical.State.active phys) (Ledger.State.active (Joint.book joint)) order roof
  have run := insertReturn old first denied
  have room := withinPrev (withinPrev (Funding.minimum old.run.funds.localBound))
  have book := SetLog.insert x y w archive (Ledger.State.sync (Joint.book joint)) room sc charge
  have sites := insertionSites (gate := Regular.Gate.code) x y (.conjIntro old.sites old.past) charge old.early sc
  have post := registerInsert x y c old.data full book
  have J := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft post))
  have pos := Proof.conjLeft (completed ((source driver).budget p) y first).right
  have calls := insertCallers x y log p old.early old.live pos (Joint.diag J) charge sc
    (SetNumbers.agreement (leftIndependent _ sc)) (SetNumbers.agreement (rightIndependent _ sc))
  refine respondOutputs (c := insertProof ((source driver).budget p) s y log w i b c)
    (Clear.special _ _ _ _ _ _ _ _ _ _ (Clear.special _ _ _ _ _ _ _ _ _ _ clr))
    sites (Store.atInsertion x y c old.data) post denied (Support.Check.Origin.insertKey i b c)
    (insertVerified _ first (Joint.diag J) (.conjLeft calls) (.conjRight calls)) ?_ ?_ run
  · exact Tree.object (Tree.combine (Tree.leaf (by decide) (inactive (j := 1) (by decide)))
      (Tree.combine (Tree.leaf (by decide) (inactive (j := 1) (by decide)))
        (Tree.combine (Tree.leaf (by decide) (inactive (j := 1) (by decide)))
          (Tree.leaf (by decide) (inactive (j := 1) (by decide))))))
  · exact Geometry.object (Geometry.combine (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide)))
      (Geometry.combine (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide)))
        (Geometry.combine (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide)))
          (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide))))))

def dispatchCollectOutputs (clr : Proof Δ (Clear.archive log)) (old : Running Δ driver replayGate p j g s
      (Funding.terminal 19 (pair a c) ctx) ctx pc w xs log stack trees ann refs ms cs)
    (full : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (idx : Proof Δ (Inputs.inRange (Env.obj w) a))
    (sc : Proof Δ (fitsAt (.unary .succ (.unary .succ (size (Env.obj w)))) c))
    (denied : Proof Δ (mem ctx (neg (collectTarget a c)))) : Outputs Δ driver p j := by
  let x := Anchor.index s g
  have ready := Proof.conjLeft (Proof.conjLeft full)
  have joint := Proof.conjLeft ready
  have archive := Proof.conjRight (Proof.conjRight ready)
  have charge := payment (Proof.conjLeft old.sites) old.data denied
  have run := collectReturn old denied
  have room := withinPrev (withinPrev (Funding.minimum old.run.funds.localBound))
  have book := SetLog.collect x archive room old.early sc charge
  have sites := collectionSites (gate := Regular.Gate.code) x (.conjIntro old.sites old.past) charge old.early idx sc
  have post := registerCollect x a c old.data full book
  have J := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft post))
  have call := collectionCaller x log p old.early old.live (Joint.diag J) charge idx sc
    (SetNumbers.agreement (collectionIndependent _ _ sc))
  refine respondOutputs (c := collectProof ((source driver).budget p) s x log w a c)
    (Clear.special _ _ _ _ _ _ _ _ _ _ clr)
    sites (Store.atCollection x a c old.data) post denied (Support.Check.Origin.collectionKey a c)
    (collectVerified _ (Joint.diag J) call) ?_ ?_ run
  · exact Tree.object (Tree.leaf (by decide) (inactive (j := 1) (by decide)))
  · exact Geometry.object (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide)))

end Seal.Full

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
