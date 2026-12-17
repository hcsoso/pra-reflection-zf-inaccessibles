import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackQuotedSites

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

def calcCasesOutputs (clr : Proof Δ (Clear.archive log)) (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (more : SiteOutputs driver Δ p i x ctx w Depth.pending) : SiteOutputs driver Δ p i x ctx w Depth.remaining := by
  rintro j path lt ⟨t,o,m,Γ⟩ h valid leaf
  let test := Formula.conj (.conj (.eq x (Library.address (j,path)))
    (Internal.lower (size (Env.obj w)) (.numeral o))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft (Proof.conjLeft e)).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have st := old.weaken test
  have hh := PRA.under test joint
  have ar := Joint.sound (.conjLeft (.conjLeft (.conjLeft hh)))
  have ok := valid.2
  cases t
  case calculate a b cert =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have key := Encode.join (Encode.ident (Δ := test :: Δ) (num a)) (Encode.ident (num b))
    have shape := Encode.cell 0 (Encode.tag 27 key) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 6 key)))
    exact Candidates.introduce (dispatchOutputs (PRA.under _ clr) (active.direct (Calc.dispatch _ _ _ _ _ _ _ _ _ (by decide))
      (Calc.send27 _ _ _ _ _) hit (Calc.plain (by decide)))
      (numericAtom st.data hh (.inl rfl) hit
        (Deep.calculate (a := a) (b := b) (e := cert) st.data ar same ok.1 hit)))
  case rowEq a b X cert =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ex := numeralEquation (Δ := test :: Δ) Encode.args X
    have tail := Encode.join (Encode.ident (num b)) ex
    have shape := Encode.cell 0 (Encode.tag 29 (Encode.join (Encode.ident (num a)) tail))
      same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 5 tail)))
    exact Candidates.introduce (dispatchOutputs (PRA.under _ clr) (active.direct (Calc.dispatch _ _ _ _ _ _ _ _ _ (by decide))
      (Calc.send29 _ _ _ _ _ _) hit (Calc.plain (by decide)))
      (rowEq (a := a) (b := b) (e := cert) st.data hh same ok.1.2
        (memberBridge (presentAt same ok.1.1 (Encode.tag 5 (Encode.join (Encode.ident (num a)) ex)))) hit))
  case predCases a =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have key := Encode.ident (Δ := test :: Δ) (num a)
    have shape := Encode.cell 0 (Encode.tag 30 key) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have z := Encode.tag (Δ := test :: Δ) 1 Encode.zero
    have zero := memberBridge (presentAt same ok.1.2
      (Encode.tag 8 (Encode.tag 6 (Encode.join key z))))
    have one := Encode.tag (Δ := test :: Δ) 2 (Encode.tag 0 Encode.zero)
    have body := Encode.tag 6 (Encode.join (Shift.quoted a).symmEq one)
    have pos := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 11 body)))
    let value := Term.binary numberAt w (val (num a))
    refine Candidates.introduce (Candidates.branch (P := .eq value .zero) (Q := nonzeroTerm value) (.impIntro (.logical (.premise .zero))) ?_ ?_)
    · exact (dispatchOutputs (PRA.under _ (PRA.under _ clr)) ((active.weaken _).direct (Calc.dispatch _ _ _ _ _ _ _ _ _ (by decide))
        (Calc.sendZero _ _ assumeEq) (PRA.under _ zero) (Calc.plain (by decide)))
      (numericAtom (active.weaken _).data (PRA.under _ hh) (.inl rfl) (PRA.under _ zero)
          (Deep.zero (a := a) (active.weaken _).data (PRA.under _ ar) assumeEq (PRA.under _ zero))))
    · exact (dispatchOutputs (PRA.under _ (PRA.under _ clr)) ((active.weaken _).direct (Calc.dispatch _ _ _ _ _ _ _ _ _ (by decide))
        (Calc.sendPred _ _ (branchAssumption _)) (PRA.under _ pos) (Calc.treeValid _))
      (numericWitness (active.weaken _).data (PRA.under _ hh) _ (PRA.under _ pos)
          (Deep.pred (a := a) (active.weaken _).data (PRA.under _ ar) (branchAssumption _) (PRA.under _ pos))))
  case makeGap a b =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have key := Encode.join (Encode.ident (Δ := test :: Δ) (num a)) (Encode.ident (num b))
    have shape := Encode.cell 0 (Encode.tag 31 key) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have one := Encode.tag (Δ := test :: Δ) 2 (Encode.tag 0 Encode.zero)
    have sum := Encode.tag 3 (Encode.join (Shift.quoted a).symmEq one)
    have body := Encode.tag 6 (Encode.join sum (Shift.quoted b).symmEq)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 11 body)))
    exact Candidates.introduce (dispatchOutputs (PRA.under _ clr) (active.direct (Calc.dispatch _ _ _ _ _ _ _ _ _ (by decide))
      (Calc.send31 _ _ _ _ _) hit (Calc.treeValid _))
      (numericWitness st.data hh _ hit (Deep.toGap (a := a) (b := b) st.data ar same ok.1.2 hit)))
  case readGap a b =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have key := Encode.join (Encode.ident (Δ := test :: Δ) (num a)) (Encode.ident (num b))
    have shape := Encode.cell 0 (Encode.tag 32 key) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 7 key)))
    exact Candidates.introduce (dispatchOutputs (PRA.under _ clr) (active.direct (Calc.dispatch _ _ _ _ _ _ _ _ _ (by decide))
      (Calc.send32 _ _ _ _ _) hit (Calc.plain (by decide)))
      (numericAtom st.data hh (.inr rfl) hit (Deep.fromGap (a := a) (b := b) st.data ar same ok.1.2 hit)))
  all_goals exact more j path lt _ h valid leaf

end Seal.Full

namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}
open Support.Check.Origin (leftHole rightHole colHole insertionTape collectionTape)
open TriggerDraw
open SetLog (withSets)

def setCasesOutputs (clr : Proof Δ (Clear.archive log)) (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (more : SiteOutputs driver Δ p i x ctx w otherOutputs) : SiteOutputs driver Δ p i x ctx w Depth.deferredLeaf := by
  rintro j path lt ⟨t,o,m,Γ⟩ h valid leaf
  let test := Formula.conj (.conj (.eq x (Library.address (j,path)))
    (Internal.lower (size (Env.obj w)) (.numeral o))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have width := Proof.conjRight (Proof.conjLeft e)
  have eq := (Proof.conjLeft (Proof.conjLeft e)).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have st := old.weaken test
  have ok := valid.2
  cases t
  case insertFailures I B C =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ei := numeralEquation (Δ := test :: Δ) Encode.args I
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have shape := Encode.cell 0 (Encode.tag 18 (Encode.join ei (Encode.join eb (syntaxEq C)))) same Encode.zero Encode.zero
    have roof := memberBridge (presentAt same ok.1.1.2 (Encode.tag 3 eb))
    have order := memberBridge (presentAt same ok.1.2 (Encode.tag 2 (Encode.join ei eb)))
    have no := memberBridge (presentAt same ok.2 (Encode.tag 8 (insertKey I B C)))
    have scope := scopeAt (C := C) (o := o+1) (of_decide_eq_true ok.1.1.1) (incBound width)
    exact Candidates.introduce (dispatchInsertOutputs (PRA.under _ clr) (st.change (eq.eqTrans shape)) (PRA.under _ joint)
      scope roof order no)
  case collection A C =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have shape := Encode.cell 0 (Encode.tag 19 (Encode.join ea (syntaxEq C))) same Encode.zero Encode.zero
    have no := memberBridge (presentAt same ok.2 (Encode.tag 8 (collectKey A C)))
    have scope := scopeAt (C := C) (o := o+2) (of_decide_eq_true ok.1.2) (incBound (incBound width))
    have range : Proof (test :: Δ) (Inputs.inRange (Env.obj w) (.numeral A)) :=
      extendBound width (Raise.numeralLe (A+1) o (of_decide_eq_true ok.1.1))
    exact Candidates.introduce (dispatchCollectOutputs (PRA.under _ clr) (st.change (eq.eqTrans shape)) (PRA.under _ joint)
      range scope no)
  case regular => exact more j path lt _ h valid trivial
  case least => exact more j path lt _ h valid trivial
  all_goals contradiction

end Seal.Full

namespace Seal.Regular
open TriggerDraw
open Track.Batch (noteAt refAt)
variable {tape m ann₀ refs₀ ms₀ cs₀ : Term n}
open SetLog (withSets)

def regularCasesOutputs (clr : Proof Δ (Clear.state s log)) (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (more : SiteOutputs driver Δ p i x ctx w leastOutputs) : SiteOutputs driver Δ p i x ctx w otherOutputs := by
  rintro j path lt ⟨t,o,m,Γ⟩ h valid leaf
  let test := Formula.conj (.conj (.eq x (Library.address (j,path)))
    (Internal.lower (size (Env.obj w)) (.numeral o))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have width := Proof.conjRight (Proof.conjLeft e)
  have eq := (Proof.conjLeft (Proof.conjLeft e)).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have st := old.weaken test
  have ok := valid.2
  cases t
  case regular I A =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ei := numeralEquation (Δ := test :: Δ) Encode.args I
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have shape := Encode.cell 0 (Encode.tag 20 (Encode.join ei ea)) same Encode.zero Encode.zero
    have hit := memberBridge (presentAt same ok.1.2 (Encode.tag 1 (Encode.join ei ea)))
    have no := memberBridge (presentAt same ok.2 (Encode.tag 8 (targetEq A)))
    have range : Proof (test :: Δ) (Inputs.inRange (Env.obj w) (.numeral A)) :=
      extendBound width (Raise.numeralLe (A+1) o (of_decide_eq_true ok.1.1.2))
    exact Candidates.introduce (dispatchInitialOutputs A (st.change (eq.eqTrans shape)) (PRA.under _ joint)
      (PRA.under _ clr) range hit no)
  case least => exact more j path lt _ h valid trivial
  all_goals contradiction

end Seal.Regular

namespace Minimum.Build
open Seal
variable {tape : Term n}

def quotedOutputs (clr : Proof Δ (Clear.state s log)) (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
     : SiteOutputs driver Δ p i x ctx w leastOutputs := by
  rintro j path lt ⟨t,o,m,Γ⟩ h valid leaf
  cases t
  case least A t =>
    let test := Formula.conj (.conj (.eq x (Library.address (j,path)))
      (Internal.lower (size (Env.obj w)) (.numeral o))) (.eq (TreeScan.ctx x) ctx)
    have e := branchAssumption (Δ := Δ) test
    have eq := (Proof.conjLeft (Proof.conjLeft e)).eqTrans (exactAddress h)
    have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
    have ok := valid.2
    simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have fit : F.Fits o (m+1) A := of_decide_eq_true ok.1.1.1
    have le : (Minimum.lowerBody A).obj ≤ o :=
      Nat.le_trans (Nat.le_of_eq (Least.dimensions A).1) fit.1
    have width := extendBound (Proof.conjRight (Proof.conjLeft e)) (Raise.numeralLe _ _ le)
    have present := Encode.ident (Δ := test :: Δ) (form (A.instN t))
    have absent := Encode.tag (Δ := test :: Δ) 8 (Minimum.goalEq A)
    have args := Encode.join (Encode.join (Encode.ident (form A)) (Encode.ident (num t)))
      (Encode.join present absent)
    have shape := Encode.cell 0 (Encode.tag 26 args) same Encode.zero Encode.zero
    have active := (old.weaken test).change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.1.2 present)
    have denied := memberBridge (presentAt same ok.2 absent)
    exact Candidates.introduce (dispatchLeastOutputs A t
      (Minimum.Gate.acceptsAll (SetLog.choose Regular.Gate.code) A (Minimum.Gate.contains lt h))
      active (PRA.under test (.conjRight clr)) (PRA.under test joint)
      width denied hit)
  all_goals contradiction

end Minimum.Build

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
