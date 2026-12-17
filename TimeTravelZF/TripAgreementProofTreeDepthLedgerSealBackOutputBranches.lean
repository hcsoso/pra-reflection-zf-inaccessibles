import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackOutputSteps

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

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}

namespace Ordinary

def unpackOutputs (clr : Proof Δ (Clear.state s log))
    (old : Running Δ driver replayGate p i g s (unaryCell 3 d ctx l) ctx pc w xs log stack trees ann refs ms cs)
    (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (width : Proof Δ (WidthScan.valid l (size (Env.obj w))))
    (hit : Proof Δ (mem ctx (tagTerm 9 d)))
    (child : Proof Δ (provesAt Replace.scanner l (push (fst d) (push (snd d) ctx)))) : Outputs Δ driver p i := by
  have st := project old width hit child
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
    (Full.draw (Anchor.index s g) .zero
    (Full.add (Full.add check (.conjRight I) (.conjRight D) (.conjRight L) (.conjRight P) (.conjRight S) (.conjRight H))
      (.conjLeft I) (.conjLeft D) (.conjLeft L) (.conjLeft P) (.conjLeft S) (.conjLeft H)) rows)


end Ordinary

namespace Ordinary
variable (clr : Proof Δ (Clear.state s log))
  (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
  (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
include clr old check

def applyUnpackOutputs (width : Proof Δ (WidthScan.valid x (size (Env.obj w)))) : Candidates (accepts driver p i) Δ (fun R => .imp (enabled unpackRule Replace.scanner x ctx) R) := by
  let F := enabled unpackRule Replace.scanner x ctx
  have info := unpackElim (branchAssumption (Δ := Δ) F)
  have st := (old.weaken F).change (Proof.conjLeft info)
  have out := Proof.conjRight info
  exact Candidates.introduce (unpackOutputs (PRA.under F clr) st (PRA.under F check)
    (WidthScan.unpackPart (WidthScan.change (.conjLeft info) (.refl _) (PRA.under F width)))
    (memberBridge (.conjLeft out)) (.conjRight out))

end Ordinary

end Seal.Back

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}

namespace Ordinary
variable (clr : Proof Δ (Clear.state s log))
  (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
  (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
include clr old check

def applyClosedOutputs {A : F} (d : Source.Closed A) (j : Nat) (lt : j < 13)
    (same : Library.book j = Library.closed d) (zero : widthAt j = 0) :
    Candidates (accepts driver p i) Δ (fun R => .imp (enabled (ClosedUse.rule d) Replace.scanner x ctx) R) := by
  let test := enabled (ClosedUse.rule d) Replace.scanner x ctx
  have parts := ClosedUse.elim d (branchAssumption (Δ := Δ) test)
  have state := (old.weaken test).change (Proof.conjLeft parts)
  have sub := subCons (memberBridge (Proof.conjRight parts)) (subNil ctx)
  exact Candidates.introduce (Full.keepOutputs (PRA.under test clr) state (PRA.under test check) sub
    (Depth.closedRoot w d j lt same zero))

def applySavedOutputs (entry : Replace.Saved) (j : Nat) (lt : j < 13)
    (same : Library.book j = Library.saved entry)
    {A : F} {m : Nat} (read : SavedScope.Reads A m) (denied : A.neg ∈ entry.gamma)
    (exactWidth : widthAt j = m+1) :
    Candidates (accepts driver p i) Δ (fun R => .imp (enabled entry.gateP Replace.scanner x ctx) R) := by
  let test := enabled entry.gateP Replace.scanner x ctx
  have parts := entry.elim (branchAssumption (Δ := Δ) test)
  have state := (old.weaken test).change (Proof.conjLeft parts)
  have sub := subsetBridge entry.gamma.length (Proof.conjRight parts)
  have bound := SavedScope.required read denied state.data sub
  rw [← exactWidth] at bound
  exact Candidates.introduce (Full.keepOutputs (PRA.under test clr) state (PRA.under test check) sub
    (Depth.savedRoot entry j lt same bound))

end Ordinary

end Seal.Back

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}

namespace Ordinary
variable (clr : Proof Δ (Clear.state s log))
  (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
  (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
  (width : Proof Δ (WidthScan.valid x (size (Env.obj w))))
include clr old check width

def applyKeepOutputs (d : Nat) : Candidates (accepts driver p i) Δ (fun R => .imp (enabled (Keep.rule d) Replace.scanner x ctx) R) := by
  let F := enabled (Keep.rule d) Replace.scanner x ctx
  have en := branchAssumption (Δ := Δ) F
  have parts := Keep.elim en
  have state := (old.weaken F).change (Proof.conjLeft parts)
  have inc := subsetBridge d (Proof.conjLeft (Proof.conjRight parts))
  exact Candidates.introduce (Full.keepOutputs (PRA.under F clr) state (PRA.under F check) inc
    (Depth.ordinary w (.conjRight (.conjRight parts))
      (WidthScan.keepPart (WidthScan.change (.conjLeft parts) (.refl _)
        (PRA.under F width)))))

def applySingleOutputs : Candidates (accepts driver p i) Δ (fun R => .imp (enabled Single.rule Replace.scanner x ctx) R) := by
  let F := enabled Single.rule Replace.scanner x ctx
  have en := branchAssumption (Δ := Δ) F
  have details := Single.elim en
  have state := (old.weaken F).change (Proof.conjLeft details)
  have sub := subCons (memberBridge (Proof.conjLeft (Proof.conjRight details))) (subNil ctx)
  exact Candidates.introduce (Full.keepOutputs (PRA.under F clr) state (PRA.under F check) sub
    (Depth.ordinary w (.conjRight (.conjRight details))
      (WidthScan.keepPart (WidthScan.change (.conjLeft details) (.refl _)
        (PRA.under F width)))))

def applyFreshKeepOutputs : Candidates (accepts driver p i) Δ (fun R => .imp (enabled Fresh.keepRule Replace.scanner x ctx) R) := by
  let F := enabled Fresh.keepRule Replace.scanner x ctx
  let h := argument x
  have en := branchAssumption (Δ := Δ) F
  have details := Fresh.keepElim en
  have eq := Proof.conjLeft (Proof.conjRight details)
  have cellEq : Proof (F :: Δ) (.eq x (unaryCell 1 h ctx (lhs x))) :=
    (Proof.conjLeft details).eqTrans (mapTwo .nodeCode
      (mapTwo .pairCode (.refl .one) (mapTwo .pairCode (.refl (tagTerm 1 h)) eq.symmEq))
      (.refl (pair (lhs x) .zero)))
  have diag : Proof (F :: Δ) (Travel.sub h h) :=
    .conjLeft (diagonalLaw.prove diagonalRules h .zero .zero)
  have inclusion := (mapTwo Lists.included (.refl h) eq).eqTrans
    (Travel.weaken Fresh.bank (Travel.weaken Fresh.banks diag))
  have state := (old.weaken F).change cellEq
  exact Candidates.introduce (Full.keepOutputs (PRA.under F clr) state (PRA.under F check) inclusion
    (Depth.ordinary w (.conjRight (.conjRight details))
      (WidthScan.keepPart (WidthScan.change cellEq (.refl _)
        (PRA.under F width)))))

def applyInsertedOutputs : Candidates (accepts driver p i) Δ (fun R => .imp (enabled insertedRule Replace.scanner x ctx) R) := by
  let F := enabled insertedRule Replace.scanner x ctx
  have details := insertedElim (branchAssumption (Δ := Δ) F)
  have state := (old.weaken F).change (Proof.conjLeft (Proof.conjRight details))
  let t := tl (tl ctx)
  have diag : Proof (F :: Δ) (Travel.sub t t) :=
    .conjLeft (diagonalLaw.prove diagonalRules t .zero .zero)
  have inclusion : Proof (F :: Δ) (Travel.sub (withoutSecond ctx) ctx) :=
    (mapTwo Lists.included (.refl _) (Proof.conjLeft details)).eqTrans
      (subCons (memHead _ _) (Travel.weaken (hd ctx) (Travel.weaken (hd (tl ctx)) diag)))
  exact Candidates.introduce (Full.keepOutputs (PRA.under F clr) state (PRA.under F check) inclusion
    (Depth.ordinary w (.conjRight (.conjRight details))
      (WidthScan.keepPart (WidthScan.change (.conjLeft (.conjRight details)) (.refl _)
        (PRA.under F width)))))


end Ordinary

end Seal.Back

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}

namespace Ordinary
open Separate
variable (clr : Proof Δ (Clear.archive log))
  (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
  (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
  (width : Proof Δ (WidthScan.valid x (size (Env.obj w))))
include clr old check width

def applyInsertOutputs :
    Candidates (accepts driver p i) Δ (fun R => .imp (enabled (Leaf.rule 18 Leaf.insertKeys) Replace.scanner x ctx) R) := by
  let F := enabled (Leaf.rule 18 Leaf.insertKeys) Replace.scanner x ctx
  have en := branchAssumption (Δ := Δ) F
  let z := argument x
  let a := Term.unary .leftCode z
  let t := Term.unary .rightCode z
  let b := Term.unary .leftCode t
  let c := Term.unary .rightCode t
  let ys : Fin 1 → Term n := Fin.cases z Fin.elim0
  have l : Proof (F :: Δ) (.eq (.app .leftCode ys) a) := .refl _
  have r : Proof (F :: Δ) (.eq (.app .rightCode ys) t) := .refl _
  have u := unaryComp .leftCode _ ys r
  have arg := (PairRange.allPairs (Δ := F :: Δ) z).symmEq.eqTrans
    (mapTwo .pairCode (.refl a) (PairRange.allPairs t).symmEq)
  have info := Leaf.elim en
  have keys := Proof.conjRight info
  have roof := memberBridge (memTransport (.refl _) (fixedEq 3 u).symmEq (.conjLeft keys))
  have order := memberBridge (memTransport (.refl _) (Leaf.tag 2 l u).symmEq (.conjLeft (.conjRight keys)))
  have key : Proof (F :: Δ) (.eq (.app TriggerKeys.insertKey ys)
      (.unary TriggerKeys.insertKey (pair a (pair b c)))) := mapOne TriggerKeys.insertKey arg
  have hit := memberBridge (memTransport (.refl _) (fixedEq 8 key).symmEq
    (.conjLeft (.conjRight (.conjRight keys))))
  have shape := (Proof.conjLeft info).eqTrans (leafChange arg)
  have sc := WidthScan.insertPart (WidthScan.change shape (.refl _) (PRA.under F width))
  exact Candidates.introduce (Full.dispatchInsertOutputs (PRA.under F clr) ((old.weaken F).change shape)
    (PRA.under F check) sc roof order hit)

def applyCollectionOutputs :
    Candidates (accepts driver p i) Δ (fun R => .imp (enabled Replace.rule Replace.scanner x ctx) R) := by
  let F := enabled Replace.rule Replace.scanner x ctx
  have en := branchAssumption (Δ := Δ) F
  let z := argument x
  let a := Term.unary .leftCode z
  let c := Term.unary .rightCode z
  let ys : Fin 1 → Term n := Fin.cases z Fin.elim0
  have arg := (PairRange.allPairs (Δ := F :: Δ) z).symmEq
  have info := Leaf.elim (j := 19) (keys := [Lowering.fixed 8 TriggerKeys.collectKey]) en
  have key : Proof (F :: Δ) (.eq (.app TriggerKeys.collectKey ys)
      (.unary TriggerKeys.collectKey (pair a c))) := mapOne TriggerKeys.collectKey arg
  have hit := memberBridge (memTransport (.refl _) (fixedEq 8 key).symmEq (.conjLeft (.conjRight info)))
  have shape := (Proof.conjLeft info).eqTrans (leafChange arg)
  have sc := WidthScan.collectPart (WidthScan.change shape (.refl _) (PRA.under F width))
  exact Candidates.introduce (Full.dispatchCollectOutputs (PRA.under F clr) ((old.weaken F).change shape)
    (PRA.under F check) (.conjLeft sc) (.conjRight sc) hit)

end Ordinary

end Seal.Back

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}

namespace Ordinary
open Separate
variable (clr : Proof Δ (Clear.archive log))
  (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
  (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
include clr old check

def applyEdgeOutputs :
    Candidates (accepts driver p i) Δ (fun R => .imp (enabled (Leaf.rule 11 Leaf.edgeKeys) Replace.scanner x ctx) R) := by
  let F := enabled (Leaf.rule 11 Leaf.edgeKeys) Replace.scanner x ctx
  have en := branchAssumption (Δ := Δ) F
  let z := argument x
  let a := Term.unary .leftCode z
  let b := Term.unary .rightCode z
  let ys : Fin 1 → Term n := Fin.cases z Fin.elim0
  have l : Proof (F :: Δ) (.eq (.app .leftCode ys) a) := .refl _
  have r : Proof (F :: Δ) (.eq (.app .rightCode ys) b) := .refl _
  have info := Leaf.elim en
  have keys := Proof.conjRight info
  have pos := memberBridge (memTransport (.refl _) (Leaf.tag 1 l r).symmEq (.conjLeft keys))
  have hit := memberBridge (memTransport (.refl _) (fixedEq 8 (Leaf.tag 2 l r)).symmEq
    (.conjLeft (.conjRight keys)))
  have shape := (.conjLeft info : Proof (F :: Δ) (.eq x (Leaf.cell 11 z ctx))).eqTrans
    (leafChange (PairRange.allPairs z).symmEq)
  have st := old.weaken F
  have hh := PRA.under F check
  have P := Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjLeft hh)))
  exact Candidates.introduce (Full.dispatchOutputs (PRA.under F clr)
    ((st.change shape).graph (q := 2) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send11 a b ctx w xs) hit)
    (Full.pathReturn st.data hh (Physical.edge st.data (Physical.State.active P) pos) hit))

def applyTransOutputs :
    Candidates (accepts driver p i) Δ (fun R => .imp (enabled (Leaf.rule 10 Leaf.transKeys) Replace.scanner x ctx) R) := by
  let F := enabled (Leaf.rule 10 Leaf.transKeys) Replace.scanner x ctx
  have en := branchAssumption (Δ := Δ) F
  let z := argument x
  let a := Term.unary .leftCode z
  let t := Term.unary .rightCode z
  let b := Term.unary .leftCode t
  let c := Term.unary .rightCode t
  let ys : Fin 1 → Term n := Fin.cases z Fin.elim0
  have l : Proof (F :: Δ) (.eq (.app .leftCode ys) a) := .refl _
  have r : Proof (F :: Δ) (.eq (.app .rightCode ys) t) := .refl _
  have u := unaryComp .leftCode _ ys r
  have v := unaryComp .rightCode _ ys r
  have info := Leaf.elim en
  have keys := Proof.conjRight info
  have left := memberBridge (memTransport (.refl _) (Leaf.tag 2 l u).symmEq (.conjLeft keys))
  have right := memberBridge (memTransport (.refl _) (Leaf.tag 2 u v).symmEq (.conjLeft (.conjRight keys)))
  have hit := memberBridge (memTransport (.refl _) (fixedEq 8 (Leaf.tag 2 l v)).symmEq
    (.conjLeft (.conjRight (.conjRight keys))))
  have pair := (PairRange.allPairs (Δ := F :: Δ) z).symmEq.eqTrans
    (mapTwo .pairCode (.refl a) (PairRange.allPairs t).symmEq)
  have shape := (.conjLeft info : Proof (F :: Δ) (.eq x (Leaf.cell 10 z ctx))).eqTrans
    (leafChange pair)
  have st := old.weaken F
  have hh := PRA.under F check
  have P := Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjLeft hh)))
  exact Candidates.introduce (Full.dispatchOutputs (PRA.under F clr)
    ((st.change shape).graph (q := 2) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send10 a b c ctx w xs) hit)
    (Full.pathReturn st.data hh (Physical.trans st.data (Physical.State.active P)
      (Physical.State.board P) left right) hit))

def applyRoofOutputs :
    Candidates (accepts driver p i) Δ (fun R => .imp (enabled (Leaf.rule 17 Leaf.roofKeys) Replace.scanner x ctx) R) := by
  let F := enabled (Leaf.rule 17 Leaf.roofKeys) Replace.scanner x ctx
  have en := branchAssumption (Δ := Δ) F
  let z := argument x
  let a := Term.unary .leftCode z
  let b := Term.unary .rightCode z
  let ys : Fin 1 → Term n := Fin.cases z Fin.elim0
  have l : Proof (F :: Δ) (.eq (.app .leftCode ys) a) := .refl _
  have r : Proof (F :: Δ) (.eq (.app .rightCode ys) b) := .refl _
  have zero := numeralEquation (Δ := F :: Δ) ys 0
  have path {u : Program 1} {v : Term n} (eq : Proof (F :: Δ) (.eq (.app u ys) v)) :
      Proof (F :: Δ) (.eq (.app (Leaf.rel 2 (succ.apply₁ u) (constNat 1 0)) ys) (Multi.path v)) :=
    Leaf.tag 2 ((unaryComp .succ _ ys eq).eqTrans
      ((addSucc v .zero).eqTrans (mapOne .succ (addZero _))).symmEq) zero
  have mark := fixedEq 8 (fixedEq 10 (Leaf.tag 9 (fixedEq 3 zero)
    (Leaf.tag 9 (path l) (path r))))
  have info := Leaf.elim en
  have hit := memberBridge (memTransport (.refl _) mark.symmEq (.conjLeft (.conjRight info)))
  have shape := (.conjLeft info : Proof (F :: Δ) (.eq x (Leaf.cell 17 z ctx))).eqTrans
    (leafChange (PairRange.allPairs z).symmEq)
  have st := old.weaken F
  exact Candidates.introduce (Full.dispatchOutputs (PRA.under F clr) ((st.change shape).common hit)
    (Full.common st.data (PRA.under F check) st.live g hit))

def applyFreshLeafOutputs :
    Candidates (accepts driver p i) Δ (fun R => .imp (enabled Fresh.leafRule Replace.scanner x ctx) R) := by
  let F := enabled Fresh.leafRule Replace.scanner x ctx
  have info := Fresh.leafElim (branchAssumption (Δ := Δ) F)
  have context := Proof.conjRight info
  have hit := memberBridge (memTransport context (.refl _) (presentHead _ _))
  have shape : Proof (F :: Δ) (.eq x (Funding.terminal 21 .zero ctx)) :=
    (Proof.conjLeft info).eqTrans (mapTwo .nodeCode (mapTwo .pairCode (.refl _)
      (mapTwo .pairCode (.refl _) context.symmEq)) (.refl _))
  have st := old.weaken F
  exact Candidates.introduce (Full.dispatchOutputs (PRA.under F clr) ((st.change shape).bank hit)
    (Full.newBank st.data (PRA.under F check) g hit))

end Ordinary

end Seal.Back

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}

namespace Ordinary
variable (clr : Proof Δ (Clear.archive log))
  (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
  (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
include clr old check

def clashOutputs (eq : Proof Δ (.eq x (TreeScan.clashCell f ctx)))
    (hit : Proof Δ (mem ctx f)) (denied : Proof Δ (mem ctx (neg f))) : Outputs Δ driver p i := by
  have ret := old.arrive denied (Store.clashStep (.conjLeft old.sites) old.data
    (old.change eq).run.site.sync denied hit)
  have base := Proof.conjLeft (Proof.conjLeft check)
  have J := Proof.conjLeft base
  exact Full.dispatchOutputs clr ret (Full.applyAt check old.data denied (Context.select (Store.current old.data) hit)
    (Inspect.select (.conjRight (Joint.guard J)) hit)
    (Deep.select (.conjRight (Joint.sound J)) hit)
    (TreeCheck.select (Ledger.State.active (Joint.book J)) hit)
    (Physical.select (Physical.State.active (.conjLeft (.conjRight base))) hit)
    (Tree.select (Seal.State.active (.conjLeft (.conjRight (.conjLeft check)))) hit)
    (Geometry.select (Geometry.State.active (.conjRight (.conjRight check))) hit))


def splitOutputs (eq : Proof Δ (.eq x (TreeScan.terminal f h ctx)))
    (left : Proof Δ (mem ctx f)) (right : Proof Δ (mem ctx h))
    (denied : Proof Δ (mem ctx (neg (joinCode 9 f h)))) : Outputs Δ driver p i := by
  have ret := old.arrive denied (Store.splitStep (.conjLeft old.sites) old.data
    (old.change eq).run.site.sync left right denied)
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
  refine Full.dispatchOutputs clr ret (Full.applyAt check old.data denied (Reframe.join .zero l r) ?_ ?_ ?_ ?_ ?_ ?_)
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


end Ordinary

namespace Ordinary
variable (clr : Proof Δ (Clear.archive log))
  (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
  (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
include clr old check

def applyClashOutputs : Candidates (accepts driver p i) Δ (fun R => .imp (enabled clashRule Replace.scanner x ctx) R) := by
  let F := enabled clashRule Replace.scanner x ctx
  have info := clashElim (branchAssumption (Δ := Δ) F)
  have hits := Proof.conjRight info
  exact Candidates.introduce (clashOutputs (PRA.under F clr) (old.weaken F) (PRA.under F check)
    (.conjLeft info) (memberBridge (.conjLeft hits)) (memberBridge (.conjRight hits)))

def applySplitOutputs : Candidates (accepts driver p i) Δ (fun R => .imp (enabled splitRule Replace.scanner x ctx) R) := by
  let F := enabled splitRule Replace.scanner x ctx
  have info := terminalElim (branchAssumption (Δ := Δ) F)
  have hits := Proof.conjRight info
  have rest := Proof.conjRight hits
  exact Candidates.introduce (splitOutputs (PRA.under F clr) (old.weaken F) (PRA.under F check)
    (.conjLeft info) (memberBridge (.conjLeft hits)) (memberBridge (.conjLeft rest))
    (memberBridge (.conjRight rest)))

end Ordinary

end Seal.Back

namespace DynamicRows
open Cert.Retype (atPosition original)
variable {op : Program 2} {arg : Term n}

open Seal
variable {tape : Term n}

variable (ops : Reindexing n)
    (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (width : Proof Δ (WidthScan.valid x (size (Env.obj w))))
    (clr : Proof Δ (Clear.state s log))
    (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
include ops old width clr check

def applyWitnessOutputs :
    Candidates (accepts driver p i) Δ (fun R => .imp (enabled witnessRule Replace.scanner x ctx) R) := by
  let F := enabled witnessRule Replace.scanner x ctx
  let a := lhs (Cert.Vault.witnessValue ctx xs (argument x))
  obtain ⟨op,arg,moves⟩ := ops.lift (Δ := F :: Δ) labels tape ((source driver).budget p)
    p s log w a ctx xs cs
  exact Candidates.introduce (enterOutputs (old.weaken F) (PRA.under F width) (PRA.under F clr)
    (PRA.under F check) (branchAssumption F) moves)

def applyInstanceOutputs :
    Candidates (accepts driver p i) Δ (fun R => .imp (enabled Inst.rule Replace.scanner x ctx) R) := by
  let F := enabled Inst.rule Replace.scanner x ctx
  have state := old.weaken F
  have active := PRA.under F check
  exact Candidates.introduce (instantiateOutputs state (PRA.under F width) (PRA.under F (.conjRight clr))
    active (branchAssumption F) (fun inside hit eq => recoverBody ops state.data active inside hit eq))

end DynamicRows

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
