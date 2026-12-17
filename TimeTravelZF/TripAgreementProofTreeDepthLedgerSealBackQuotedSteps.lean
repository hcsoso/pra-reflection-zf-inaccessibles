import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackOutputScanner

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

def clashOutputs (clr : Proof Δ (Clear.archive log)) (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (ok : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (A : F) (h : Reach (startAt idx) path ⟨.clash A,o,m,Γ⟩)
    (valid : (Aux.Tree.clash A).check o m Γ = true)
    (addr : Proof Δ (.eq x (Library.address (idx,path)))) : Outputs Δ driver p i := by
  have ret := Running.quotedClash A h valid addr old
  simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at valid
  have eq := addr.eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have ea := Encode.ident (Δ := Δ) (form A)
  have denied := memberBridge (presentAt same valid.2 (Encode.tag 8 ea))
  have hit := memberBridge (presentAt same valid.1 ea)
  have base := Proof.conjLeft (Proof.conjLeft ok)
  have J := Proof.conjLeft base
  exact dispatchOutputs clr ret (applyAt ok old.data denied (Context.select (Store.current old.data) hit)
    (Inspect.select (.conjRight (Joint.guard J)) hit)
    (Deep.select (.conjRight (Joint.sound J)) hit)
    (TreeCheck.select (Ledger.State.active (Joint.book J)) hit)
    (Physical.select (Physical.State.active (.conjLeft (.conjRight base))) hit)
    (Tree.select (Seal.State.active (.conjLeft (.conjRight (.conjLeft ok)))) hit)
    (Geometry.select (Geometry.State.active (.conjRight (.conjRight ok))) hit))

end Seal.Full

namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

def splitOutputs (clr : Proof Δ (Clear.archive log)) (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (check : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (A B : F) (u v : Aux.Tree)
    (h : Reach (startAt idx) path ⟨.split A B u v,o,m,Γ⟩)
    (ok : Library.Site.Valid ⟨.split A B u v,o,m,Γ⟩)
    (addr : Proof Δ (.eq x (Library.address (idx,path)))) : Outputs Δ driver p i := by
  have ret := Running.quotedSplit A B u v h ok addr old
  simp only [Library.Site.Valid,Normal,Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  obtain ⟨⟨ma,mb,rfl,rfl⟩,⟨⟨no,_⟩,_⟩⟩ := ok
  have eq := addr.eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have ea := Encode.ident (Δ := Δ) (form A)
  have eb := Encode.ident (Δ := Δ) (form B)
  have denied := memberBridge (presentAt same no (Encode.tag 8 (Encode.tag 9 (Encode.join ea eb))))
  have left := memberBridge (presentAt same ma ea)
  have right := memberBridge (presentAt same mb eb)
  have l := Store.lookup old.data left
  have r := Store.lookup old.data right
  have base := Proof.conjLeft (Proof.conjLeft check)
  have J := Proof.conjLeft base
  have I := Proof.conjRight (Joint.guard J)
  have D := Proof.conjRight (Joint.sound J)
  have L := Ledger.State.active (Joint.book J)
  have P := Physical.State.active (Proof.conjLeft (Proof.conjRight base))
  have S := Seal.State.active (Proof.conjLeft (Proof.conjRight (Proof.conjLeft check)))
  have H := Geometry.State.active (.conjRight (Proof.conjRight check))
  refine dispatchOutputs clr ret (applyAt check old.data denied (Reframe.join .zero l r) ?_ ?_ ?_ ?_ ?_ ?_)
  · exact Inspect.combine
      (Depth.Rebind.preserve (.conjLeft l) (Inspect.select I left))
      (Depth.Rebind.preserve (.conjLeft r) (Inspect.select I right))
  · exact Deep.combine
      (Deep.reframe w (.conjLeft l) (Deep.select D left))
      (Deep.reframe w (.conjLeft r) (Deep.select D right))
  · exact TreeCheck.combine
      (Ledger.Rebind.preserve (.conjLeft l) (TreeCheck.select L left))
      (Ledger.Rebind.preserve (.conjLeft r) (TreeCheck.select L right))
  · exact Physical.combine
      (ReframeCheck.physical (.conjLeft l) (Physical.select P left))
      (ReframeCheck.physical (.conjLeft r) (Physical.select P right))
  · exact Tree.combine
      (ReframeCheck.seals (.conjLeft l) (Tree.select S left))
      (ReframeCheck.seals (.conjLeft r) (Tree.select S right))
  · exact Geometry.combine
      (Geometry.rebind (.conjLeft l) (Geometry.select H left))
      (Geometry.rebind (.conjLeft r) (Geometry.select H right))

end Seal.Full

namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

def unpackOutputs (clr : Proof Δ (Clear.state s log)) (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (check : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (A B : F) (u : Aux.Tree) (lt : idx < 13)
    (h : Reach (startAt idx) path ⟨.unpack A B u,o,m,Γ⟩)
    (ok : (Aux.Tree.unpack A B u).check o m Γ = true)
    (addr : Proof Δ (.eq x (Library.address (idx,path))))
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral o))) : Outputs Δ driver p i := by
  have st := Running.quotedUnpack A B u lt h ok addr bound old
  simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  have eq := addr.eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have key := Encode.join (Encode.ident (Δ := Δ) (form A)) (Encode.ident (form B))
  have hit := memberBridge (presentAt same ok.1 (Encode.tag 9 key))
  have tree := Store.lookup old.data hit
  have kids := Proof.conjRight (ProofTree.split (Proof.conjLeft tree))
  have env := Proof.conjRight tree
  have rows := Context.add (Context.add (Store.current old.data)
    (Context.changeEnv env (Context.useExact (.conjRight kids))))
    (Context.changeEnv env (Context.useExact (.conjLeft kids)))
  have base := Proof.conjLeft (Proof.conjLeft check)
  have J := Proof.conjLeft base
  have I := Inspect.split (Proof.conjLeft tree) (Inspect.select (.conjRight (Joint.guard J)) hit)
  have D := Deep.split (Proof.conjLeft tree) (Deep.select (.conjRight (Joint.sound J)) hit)
  have L := TreeCheck.split (Proof.conjLeft tree)
    (TreeCheck.select (Ledger.State.active (Joint.book J)) hit)
  have P := Physical.split (Proof.conjLeft tree)
    (Physical.select (Physical.State.active (.conjLeft (.conjRight base))) hit)
  have S := Tree.split (Proof.conjLeft tree)
    (Tree.select (Seal.State.active (.conjLeft (.conjRight (.conjLeft check)))) hit)
  have H := Geometry.split (Proof.conjLeft tree)
    (Geometry.select (Geometry.State.active (.conjRight (.conjRight check))) hit)
  exact emitRun st (Clear.draw _ _ _ clr (Funding.enough old.run.funds.localBound))
    (draw (Anchor.index s g) .zero
    (add (add check (.conjRight I) (.conjRight D) (.conjRight L) (.conjRight P) (.conjRight S) (.conjRight H))
      (.conjLeft I) (.conjLeft D) (.conjLeft L) (.conjLeft P) (.conjLeft S) (.conjLeft H)) rows)

end Seal.Full

namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}
open Cert.Vault.Correspondence (agreement)

def quotedObjectInstanceOutputs (clr : Proof Δ (Clear.archive log)) (A : F) (b : Nat) (u : Aux.Tree)
    (h : Reach (startAt idx) path ⟨.instanceAt A b u,o,m,Γ⟩)
    (ok : Library.Site.Valid ⟨.instanceAt A b u,o,m,Γ⟩)
    (addr : Proof Δ (.eq x (Library.address (idx,path))))
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral o)))
    (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs)) : Outputs Δ driver p i := by
  have ret := Running.quotedObjectInstance A b u h ok addr bound old
  simp only [Library.Site.Valid,Normal,Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  obtain ⟨⟨pos,rfl⟩,⟨⟨fit,negative⟩,_⟩⟩ := ok
  have eq := addr.eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have ea := Encode.ident (Δ := Δ) (form A)
  have no := memberBridge (presentAt same negative (Encode.tag 8 (Encode.tag 10 ea)))
  let y := val (n := n) (form (A.inst b))
  have prem : Proof (Δ) (.eq (Exit.premise (TreeScan.clashCell y (deniedCtx y ctx))) y) :=
    Inst.suppliedEq (cellContext _ _ _ _ _)
  have hit := memberBridge (presentAt same pos prem.symmEq)
  have inside : Proof Δ (inRange (Env.obj w) (val (lit b))) :=
    replaceBound (.refl _) (mapOne .succ (numeralEquation Encode.args b).symmEq)
      (extendBound bound (Raise.numeralLe (b+1) o (of_decide_eq_true fit)))
  exact dispatchOutputs clr ret (objectInstance A b old.data inside old.live joint prem hit no)

def quotedNumberInstanceOutputs (clr : Proof Δ (Clear.archive log)) (A : F) (b : Num) (u : Aux.Tree)
    (h : Reach (startAt idx) path ⟨.instanceN A b u,o,m,Γ⟩)
    (ok : Library.Site.Valid ⟨.instanceN A b u,o,m,Γ⟩)
    (addr : Proof Δ (.eq x (Library.address (idx,path))))
    (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs)) : Outputs Δ driver p i := by
  have ret := Running.quotedNumberInstance A b u h ok addr old
  simp only [Library.Site.Valid,Normal,Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  obtain ⟨⟨pos,rfl⟩,⟨⟨fit,negative⟩,_⟩⟩ := ok
  have eq := addr.eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have ea := Encode.ident (Δ := Δ) (form A)
  have no := memberBridge (presentAt same negative (Encode.tag 8 (Encode.tag 11 ea)))
  let y := val (n := n) (form (A.instN b))
  have prem : Proof (Δ) (.eq (Exit.premise (TreeScan.clashCell y (deniedCtx y ctx))) y) :=
    Inst.suppliedEq (cellContext _ _ _ _ _)
  have hit := memberBridge (presentAt same pos prem.symmEq)
  exact dispatchOutputs clr ret (numericInstance A b old.data joint prem hit no)

end Seal.Full

namespace Seal.Regular
open TriggerDraw
open Track.Batch (noteAt refAt)
variable {tape m ann₀ refs₀ ms₀ cs₀ : Term n}
open SetLog (withSets)

def dispatchInitialOutputs (I : Nat)
    (old : Running Δ driver replayGate p j g s (Funding.terminal 20 (pair i (.numeral I)) ctx)
      ctx pc w xs log stack trees ann refs ms cs)
    (active : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (clear : Proof Δ (Clear.state s log))
    (range : Proof Δ (Inputs.inRange (Env.obj w) (.numeral I)))
    (hit : Proof Δ (mem ctx (joinCode 1 i (.numeral I))))
    (no : Proof Δ (mem ctx (neg (target (.numeral I))))) :
    Outputs Δ driver p j := by
  have reg := initialRegistration I old active clear range hit no
  have info := initialWitness I old active range hit reg
  have final := Proof.conjRight (Proof.conjRight reg)
  have phys := Physical.State.active (Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjLeft active))))
  have sync := initialReturn old phys (.conjLeft clear) hit no
  exact Full.respondOutputs (.conjLeft (.conjRight reg)) (.conjLeft reg)
    (.conjLeft final) (.conjRight final) no (.refl _) info.proof info.record info.geometry
    sync

end Seal.Regular

namespace Minimum.Build
open Seal
variable {tape : Term n}

def dispatchLeastOutputs (A : F) (t : Num) (ok : Accepts (Minimum.Gate.chain (SetLog.choose Regular.Gate.code) Minimum.Gate.catalog) A)
    (old : Running Δ driver replayGate p i g s (Funding.terminal 26 (operands A t a) ctx)
      ctx pc w xs log stack trees ann refs ms cs)
    (clr : Proof Δ (Clear.archive log))
    (active : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral (lowerBody A).obj)))
    (denied : Proof Δ (mem ctx (neg (goal A))))
    (hit : Proof Δ (mem ctx (val (form (A.instN t))))) : Outputs Δ driver p i := by
  have paid := payment (Proof.conjLeft old.sites) old.data denied
  have budget : Proof Δ (funds A ((source driver).budget p) s w) :=
    .conjIntro paid (.conjIntro old.early (.conjIntro bound old.live))
  let k := Truth.value w t
  let x := Anchor.index s g
  have checks := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft active))
  have issued := generationActive A x k ok budget old.data (.conjIntro old.sites old.past) clr active denied
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight issued))
  have post := Proof.conjRight (Proof.conjRight (Proof.conjRight issued))
  have request := emitMinimum A t g a pc budget old.data checks denied hit
  have run := trip A t old.run.site.sync (enough old.run.funds.localBound)
    (Proof.conjLeft old.sites) old.data denied (Proof.conjLeft request)
  have stackRows := Store.current (Proof.conjLeft (build A x k budget old.data checks denied))
  have yes := premiseAt rows (Proof.conjLeft (Proof.conjLeft (Proof.conjLeft post))) hit
  have data := Proof.conjRight (offerFromStack A t yes stackRows)
  let d := pick ctx xs (neg (goal A))
  let c := pick ctx cs (neg (goal A))
  let N := (source driver).budget p
  let z := generation A N s x k d w c log stack trees
  let y := pick ctx xs (val (form (A.instN t)))
  let no := recordAt d (count (mid N s x (lengthTwo k))) w k
  have drawn := offerDrawing A w k y no (proofs z) (numberBody A t rows post hit)
  exact Full.respondOutputs (.conjLeft (.conjRight issued)) (.conjLeft issued) rows post denied
    (.refl _) (.conjIntro data (.conjLeft drawn)) (.conjLeft (.conjRight drawn))
    (.conjRight (.conjRight drawn)) run

end Minimum.Build

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
