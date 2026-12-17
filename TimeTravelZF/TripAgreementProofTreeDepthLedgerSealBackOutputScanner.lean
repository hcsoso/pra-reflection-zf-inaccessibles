import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackOutputBranches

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


/-- Arithmetic stock entries retain their checked calculation, even when the
scanner gives us no path into the catalogue. Only the context is needed. -/
def stockOutputs (clr : Proof Δ (Clear.archive log)) (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (entry : Stock.Entry) (valid : entry.valid) :
    Candidates (accepts driver p i) Δ (fun R => .imp
      (.conj (.eq x (.binary (Source.Quote.addr entry.tree entry.ctx) .zero .zero))
        (.eq ctx (Stock.ctxAt entry .zero .zero))) R) := by
  rcases entry with ⟨t,Γ⟩
  let test := Formula.conj (.eq x (.binary (Source.Quote.addr t Γ) .zero .zero))
    (.eq ctx (Stock.ctxAt ⟨t,Γ⟩ .zero .zero))
  have e := branchAssumption (Δ := Δ) test
  have eq := Proof.conjLeft e
  have same : Builds (test :: Δ) (Encode.env Γ) ctx := (Proof.conjRight e).symmEq
  have st := old.weaken test
  have hh := PRA.under test joint
  have ar := Joint.sound (.conjLeft (.conjLeft (.conjLeft hh)))
  have ok := valid.2 0 0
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
        (Deep.calculate (a := a) (b := b) (e := cert) st.data ar same ok.1 hit)) )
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
  case nonzero a cert =>
    exact Candidates.close (.impIntro (Deep.impossible (a := a) (e := cert) (o := 0) (m := 0)
      st.data ar same ok))
  all_goals exact False.elim (Bool.noConfusion valid.1)

end Seal.Full

namespace Seal.Back.Ordinary
variable {tape : Term n}

def pieces (driver : Program 4) (Δ : List (Formula n)) (p i x ctx : Term n) :=
  ∀ {q : Program 3}, Replace.Branch q →
    Candidates (accepts driver p i) Δ (fun R => .imp (enabled q Replace.scanner x ctx) R)

def branchOutputs
    (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (clr : Proof Δ (Clear.state s log))
    (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (width : Proof Δ (WidthScan.valid x (size (Env.obj w)))) :
    pieces driver Δ p i x ctx := by
  intro q br
  cases br
  case cut =>
    let F := enabled cutRule Replace.scanner x ctx
    have en := branchAssumption (Δ := Δ) F
    have info := cutElim (rule := Replace.scanner) (x := x) (g := ctx) (.conjLeft en) (.conjRight en)
    have kids := Proof.conjRight info
    have pass := WidthScan.atCut (PRA.under F width) en
    have sizes := Proof.conjRight pass
    exact Candidates.introduce (Full.cutOutputs (PRA.under F clr) ((old.weaken F).change (.conjLeft info))
      (PRA.under F check) (Depth.ordinary w (.conjLeft kids) (.conjLeft sizes))
      (Depth.ordinary w (.conjRight kids) (.conjRight sizes))
      (checkedCut (old.weaken F) (.conjLeft pass)))
  case insert => exact applyInsertOutputs (.conjRight clr) old check width
  case collection => exact applyCollectionOutputs (.conjRight clr) old check width
  case diagonal => exact applyClosedOutputs clr old check Source.diagonalLeaf 0 (by decide) rfl rfl
  case axiomLeaf j lt => exact applyClosedOutputs clr old check (Ax.leaf j) (j+6) (by omega) rfl rfl
  case symmetry => exact applyClosedOutputs clr old check Source.Clause.symmClosed 1 (by decide) rfl rfl
  case congrEq => exact applyClosedOutputs clr old check (Source.Clause.congrClosed .eq) 2 (by decide) rfl rfl
  case congrMem => exact applyClosedOutputs clr old check (Source.Clause.congrClosed .mem) 3 (by decide) rfl rfl
  case raw =>
    exact applySavedOutputs clr old check Replace.rawBook 4 (by decide) rfl
      SavedScope.raw (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl
  case join =>
    exact applySavedOutputs clr old check Replace.joinBook 5 (by decide) rfl
      SavedScope.joined (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) rfl
  case freshLeaf => exact applyFreshLeafOutputs (.conjRight clr) old check
  case roof => exact applyRoofOutputs (.conjRight clr) old check
  case edge => exact applyEdgeOutputs (.conjRight clr) old check
  case trans => exact applyTransOutputs (.conjRight clr) old check
  case clash => exact applyClashOutputs (.conjRight clr) old check
  case split => exact applySplitOutputs (.conjRight clr) old check
  case unpack => exact applyUnpackOutputs clr old check width
  case keep d _ _ => exact applyKeepOutputs clr old check width d
  case single => exact applySingleOutputs clr old check width
  case inserted => exact applyInsertedOutputs clr old check width
  case freshKeep => exact applyFreshKeepOutputs clr old check width
  case witness => exact DynamicRows.applyWitnessOutputs (Path.Retain.operations n) old width clr check
  case inst => exact DynamicRows.applyInstanceOutputs (Path.Retain.operations n) old width clr check


def alternatives {q : Program 3} (alts : Replace.Alternatives q) (steps : pieces driver Δ p i x ctx) :
    Candidates (accepts driver p i) Δ (fun R => .imp (enabled q Replace.scanner x ctx) R) := by
  match alts with
  | .stop =>
    have h : Proof (enabled (.zero 3) Replace.scanner x ctx :: Δ)
        (enabled (.zero 3) Replace.scanner x ctx) := .logical (.premise .zero)
    exact Candidates.close (.impIntro (.absurd (.impElim (.succNotZero .zero)
      ((Proof.conjRight h).symmEq.eqTrans (.equation (.zero _))))))
  | .cons head tail =>
    exact Candidates.combine (steps head) (alternatives tail steps)
      (fun l r => .impIntro (alternative (.logical (.premise .zero)) (PRA.under _ l) (PRA.under _ r)))

def scannerOutputs
    (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (clr : Proof Δ (Clear.state s log))
    (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (width : Proof Δ (WidthScan.valid x (size (Env.obj w)))) :
    Candidates (accepts driver p i) Δ (fun R => .imp (provesAt Replace.scanner x ctx) R) := by
  let stock := fun e h => Full.stockOutputs (.conjRight clr) old check e (Stock.sourceValid e h)
  let rest := alternatives Replace.restCases (branchOutputs old clr check width)
  let L := Stock.sourceStock.attach.flatMap fun e => (stock e.val e.property).terms
  refine ⟨L ++ rest.terms,?_⟩
  intro R use
  refine .impIntro (arithmeticCases Stock.sourceValid (rest := Replace.restProgram)
    (.logical (.premise .zero)) ?_ ?_)
  · intro e h _
    exact PRA.under _ ((stock e h).run (fun m => use
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨e,h⟩,List.mem_attach _ _,m⟩))))
  · exact PRA.under _ (rest.run (fun m => use (List.mem_append_right _ m)))

def legacyOutputs
    (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (clr : Proof Δ (Clear.state s log))
    (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs)) :
    Candidates (accepts driver p i) Δ (fun R => .imp (Depth.certified x ctx w) R) := by
  let F := Depth.certified x ctx w
  have both := branchAssumption (Δ := Δ) F
  exact Candidates.introduce (Candidates.applyAt (A := id)
    (scannerOutputs (old.weaken F) (PRA.under F clr) (PRA.under F check) (.conjRight both))
    (.conjLeft both))

end Seal.Back.Ordinary

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
