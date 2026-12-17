import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackQuotedSteps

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


def SiteResult (driver : Program 4) (Δ : List (Formula n)) (p i x ctx w : Term n)
    (j : Nat) (path : List Bool) (z : Library.Site) :=
  Candidates (accepts driver p i) Δ (fun R => .imp (.conj (.conj (.eq x (Library.address (j,path)))
    (Internal.lower (size (Env.obj w)) (.numeral z.objs))) (.eq (TreeScan.ctx x) ctx)) R)

def SiteOutputs (driver : Program 4) (Δ : List (Formula n)) (p i x ctx w : Term n) (pred : Aux.Tree → Prop) :=
  ∀ (j : Nat) (path : List Bool), j < 13 → ∀ z : Library.Site,
    Reach (startAt j) path z → z.Valid → pred z.tree → SiteResult driver Δ p i x ctx w j path z

def AllSites (driver : Program 4) (Δ : List (Formula n)) (p i x ctx w : Term n) :=
  ∀ (j : Nat) (path : List Bool), j < 13 → ∀ z : Library.Site,
    Reach (startAt j) path z → z.Valid → SiteResult driver Δ p i x ctx w j path z

def otherOutputs : Aux.Tree → Prop
  | .regular .. | .least .. => True
  | _ => False

def leastOutputs : Aux.Tree → Prop
  | .least .. => True
  | _ => False
namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

def logicalOutputs (clr : Proof Δ (Clear.state s log)) (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))

    (axioms : SiteOutputs driver Δ p i x ctx w Cert.Vault.outstanding) : AllSites driver Δ p i x ctx w := by
  rintro j path lt ⟨t,o,m,Γ⟩ h ok
  let test := Formula.conj (.conj (.eq x (Library.address (j,path)))
    (Internal.lower (size (Env.obj w)) (.numeral o))) (.eq (TreeScan.ctx x) ctx)
  have key := Proof.conjLeft (branchAssumption (Δ := Δ) test)
  have addr := Proof.conjLeft key
  have bound := Proof.conjRight key
  have st := old.weaken test
  have J := PRA.under test joint
  have C := PRA.under test clr
  have H := Proof.conjRight C
  have same := (Library.Encode.context (Δ := test :: Δ) h).symmEq.eqTrans
    ((ctxMap addr).symmEq.eqTrans (.conjLeft st.code))
  cases t
  case cut A u v => exact Candidates.introduce (quotedCutOutputs C A u v lt h ok.2 bound addr st J)
  case keep H u => exact Candidates.introduce (quotedKeepOutputs C H u lt h ok.2 bound addr st J)
  case unpack A B u => exact Candidates.introduce (unpackOutputs C st J A B u lt h ok.2 addr bound)
  case witness A u =>
    have ret := st.quotedObjectWitness A u lt h ok.2 addr bound
    have valid := ok.2
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at valid
    have hit := memberBridge (presentAt same valid.1 (Encode.tag 10 (Encode.ident (form A))))
    exact Candidates.introduce (emitRun ret (Clear.draw _ _ _ C (Funding.enough st.run.funds.localBound))
      (openObject g same st.data J hit))
  case witnessN A u =>
    have ret := st.quotedNumberWitness A u lt h ok.2 addr bound
    have valid := ok.2
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at valid
    have hit := memberBridge (presentAt same valid.1 (Encode.tag 11 (Encode.ident (form A))))
    exact Candidates.introduce (emitRun ret (Clear.draw _ _ _ C (Funding.enough st.run.funds.localBound))
      (openNumber g same st.data J hit))
  case clash A => exact Candidates.introduce (clashOutputs H st J A h ok.2 addr)
  case split A B u v => exact Candidates.introduce (splitOutputs H st J A B u v h ok addr)
  case instanceAt A b u =>
    exact Candidates.introduce (quotedObjectInstanceOutputs H A b u h ok addr bound st J)
  case instanceN A b u =>
    exact Candidates.introduce (quotedNumberInstanceOutputs H A b u h ok addr st J)
  case doubleNeg => exact False.elim (by simp [Library.Site.Valid,Normal] at ok)
  all_goals exact axioms j path lt _ h ok trivial

end Seal.Full

namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

def graphCasesOutputs (clr : Proof Δ (Clear.archive log)) (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (more : SiteOutputs driver Δ p i x ctx w Depth.otherLeaf) : SiteOutputs driver Δ p i x ctx w Cert.Vault.outstanding := by
  rintro j path lt ⟨t,o,m,Γ⟩ h valid leaf
  let test := Formula.conj (.conj (.eq x (Library.address (j,path)))
    (Internal.lower (size (Env.obj w)) (.numeral o))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft (Proof.conjLeft e)).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have st := old.weaken test
  have hh := PRA.under test joint
  have P := Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjLeft hh)))
  have good := Physical.State.active P
  have ok := valid.2
  cases t
  case trans A B C =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have ec := numeralEquation (Δ := test :: Δ) Encode.args C
    have shape := Encode.cell 0 (Encode.tag 10 (Encode.join ea (Encode.join eb ec))) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 2 (Encode.join ea ec))))
    exact Candidates.introduce (dispatchOutputs (PRA.under _ clr) (active.graph (q := 2) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send10 (.numeral A) (.numeral B) (.numeral C) ctx w xs) hit)
      (pathReturn st.data hh (Physical.trans st.data good (Physical.State.board P)
        (memberBridge (presentAt same ok.1.1 (Encode.tag 2 (Encode.join ea eb))))
        (memberBridge (presentAt same ok.1.2 (Encode.tag 2 (Encode.join eb ec))))) hit))
  case edge A B =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have shape := Encode.cell 0 (Encode.tag 11 (Encode.join ea eb)) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 2 (Encode.join ea eb))))
    exact Candidates.introduce (dispatchOutputs (PRA.under _ clr) (active.graph (q := 2) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send11 (.numeral A) (.numeral B) ctx w xs) hit)
      (pathReturn st.data hh (Physical.edge st.data good
        (memberBridge (presentAt same ok.1 (Encode.tag 1 (Encode.join ea eb))))) hit))
  case cover A B =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have shape := Encode.cell 0 (Encode.tag 12 (Encode.join ea eb)) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 1 (Encode.join ea eb))))
    exact Candidates.introduce (dispatchOutputs (PRA.under _ clr) (active.graph (q := 1) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send12 (.numeral A) (.numeral B) ctx w xs) hit)
      (cover st.data hh (memberBridge (presentAt same ok.1.2 (Encode.tag 2 (Encode.join ea eb))))
        (memberBridge (presentAt same ok.1.1 (Encode.tag 3 eb))) hit))
  case eqMember A B C =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have ec := numeralEquation (Δ := test :: Δ) Encode.args C
    have shape := Encode.cell 0 (Encode.tag 13 (Encode.join ea (Encode.join eb ec))) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 1 (Encode.join ea ec))))
    exact Candidates.introduce (dispatchOutputs (PRA.under _ clr) (active.graph (q := 1) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send13 (.numeral A) (.numeral B) (.numeral C) ctx w xs) hit)
      (eqMember st.data hh
        (memberBridge (presentAt same ok.1.1 (Encode.tag 0 (Encode.join ea eb))))
        (memberBridge (presentAt same ok.1.2 (Encode.tag 1 (Encode.join eb ec)))) hit))
  case refl A =>
    simp only [Aux.Tree.check,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have shape := Encode.cell 0 (Encode.tag 14 ea) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok (Encode.tag 8 (Encode.tag 0 (Encode.join ea ea))))
    exact Candidates.introduce (dispatchOutputs (PRA.under _ clr) (active.graph (q := 0) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send14 (.numeral A) ctx w xs) hit)
      (reflexive st.data hh hit))
  case eqContainer A B C =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have ec := numeralEquation (Δ := test :: Δ) Encode.args C
    have shape := Encode.cell 0 (Encode.tag 15 (Encode.join ea (Encode.join eb ec))) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 1 (Encode.join ec ea))))
    exact Candidates.introduce (dispatchOutputs (PRA.under _ clr) (active.graph (q := 1) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send15 (.numeral A) (.numeral B) (.numeral C) ctx w xs) hit)
      (eqContainer st.data hh
        (memberBridge (presentAt same ok.1.1 (Encode.tag 0 (Encode.join ea eb))))
        (memberBridge (presentAt same ok.1.2 (Encode.tag 1 (Encode.join ec eb)))) hit))
  case eqCoord A B C =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have ec := numeralEquation (Δ := test :: Δ) Encode.args C
    have shape := Encode.cell 0 (Encode.tag 16 (Encode.join ea (Encode.join eb ec))) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 0 (Encode.join eb ec))))
    exact Candidates.introduce (dispatchOutputs (PRA.under _ clr) (active.graph (q := 0) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send16 (.numeral A) (.numeral B) (.numeral C) ctx w xs) hit)
      (eqCoord st.data hh
        (memberBridge (presentAt same ok.1.1 (Encode.tag 0 (Encode.join ea eb))))
        (memberBridge (presentAt same ok.1.2 (Encode.tag 0 (Encode.join ea ec)))) hit))
  all_goals exact more j path lt _ h valid leaf

end Seal.Full

namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

def drawCasesOutputs (clr : Proof Δ (Clear.archive log)) (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (more : SiteOutputs driver Δ p i x ctx w Cert.Vault.Dynamic.Dispatch.openSite) : SiteOutputs driver Δ p i x ctx w Depth.otherLeaf := by
  rintro j path lt ⟨t,o,m,Γ⟩ h valid leaf
  let test := Formula.conj (.conj (.eq x (Library.address (j,path)))
    (Internal.lower (size (Env.obj w)) (.numeral o))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft (Proof.conjLeft e)).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have st := old.weaken test
  have hh := PRA.under test joint
  have ok := valid.2
  cases t
  case commonRoof A B =>
    simp only [Aux.Tree.check,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have shape := Encode.cell 0 (Encode.tag 17 (Encode.join ea eb)) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have pathEq (k : Nat) : Builds (test :: Δ) (form (.prec (k+1) 0)) (Multi.path (.numeral k)) :=
      Encode.tag 2 (Encode.join ((numeralEquation Encode.args (k+1)).eqTrans (numeralSum k 1).symmEq) Encode.zero)
    have mark := Encode.tag 9 (Encode.join (Encode.tag 3 Encode.zero)
      (Encode.tag 9 (Encode.join (pathEq A) (pathEq B))))
    have hit := memberBridge (presentAt same ok (Encode.tag 8 (Encode.tag 10 mark)))
    exact Candidates.introduce (dispatchOutputs (PRA.under _ clr) (active.common hit) (common st.data hh st.live g hit))
  case bankExists =>
    simp only [Aux.Tree.check,containsAt_iff] at ok
    have shape := Encode.cell 0 (Encode.tag 21 Encode.zero) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok (Encode.tag 8 (Encode.tag 10 (Encode.tag 4 Encode.zero))))
    exact Candidates.introduce (dispatchOutputs (PRA.under _ clr) (active.bank hit) (newBank st.data hh g hit))
  all_goals exact more j path lt _ h valid leaf

end Seal.Full

namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

def rowCasesOutputs (clr : Proof Δ (Clear.archive log)) (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (more : SiteOutputs driver Δ p i x ctx w Depth.further) : SiteOutputs driver Δ p i x ctx w Cert.Vault.Dynamic.Dispatch.openSite := by
  rintro j path lt ⟨t,o,m,Γ⟩ h valid leaf
  let test := Formula.conj (.conj (.eq x (Library.address (j,path)))
    (Internal.lower (size (Env.obj w)) (.numeral o))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft (Proof.conjLeft e)).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have st := old.weaken test
  have hh := PRA.under test joint
  have ok := valid.2
  cases t
  case bankMember B X =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have ex := numeralEquation (Δ := test :: Δ) Encode.args X
    have shape := Encode.cell 0 (Encode.tag 22 (Encode.join eb ex)) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have row := Encode.tag 5 (Encode.join (Encode.tag 0 Encode.zero) ex)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 11 row)))
    have top := memberBridge (presentAt same ok.1.1 (Encode.tag 4 eb))
    have mem₁ := memberBridge (presentAt same ok.1.2 (Encode.tag 1 (Encode.join ex eb)))
    exact Candidates.introduce (dispatchOutputs (PRA.under _ clr) (active.direct (Row.dispatch _ _ _ _ _ _ _ _ _ (Or.inl rfl))
      (Row.send22 (.numeral B) (.numeral X) ctx w xs) hit (Row.bankValid _))
      (bankMember st.data hh top mem₁ hit))
  case rowDown X Y t =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ex := numeralEquation (Δ := test :: Δ) Encode.args X
    have ey := numeralEquation (Δ := test :: Δ) Encode.args Y
    have key := Encode.join ex (Encode.join ey (Encode.ident (num t)))
    have shape := Encode.cell 0 (Encode.tag 24 key) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have zero := Encode.tag (Δ := test :: Δ) 0 Encode.zero
    have row := Encode.tag 5 (Encode.join zero ey)
    have less := Encode.tag 7 (Encode.join zero (Shift.quoted t).symmEq)
    have body := Encode.tag 9 (Encode.join less row)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 11 body)))
    have top := memberBridge (presentAt same ok.1.1.2 (Encode.tag 5 (Encode.join (Encode.ident (num t)) ex)))
    have mem₁ := memberBridge (presentAt same ok.1.2 (Encode.tag 1 (Encode.join ey ex)))
    exact Candidates.introduce (dispatchOutputs (PRA.under _ clr) (active.direct (Row.dispatch _ _ _ _ _ _ _ _ _ (Or.inr (Or.inl rfl)))
      (Row.send24 (.numeral X) (.numeral Y) (val (num t)) ctx w xs) hit
      (Row.downValid _))
      (rowDown (c := t) st.data hh top mem₁ hit))
  all_goals exact more j path lt _ h valid leaf

end Seal.Full

namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

def supplyCasesOutputs (clr : Proof Δ (Clear.archive log)) (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (more : SiteOutputs driver Δ p i x ctx w Depth.remaining) : SiteOutputs driver Δ p i x ctx w Depth.further := by
  rintro j path lt ⟨t,o,m,Γ⟩ h valid leaf
  let test := Formula.conj (.conj (.eq x (Library.address (j,path)))
    (Internal.lower (size (Env.obj w)) (.numeral o))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft (Proof.conjLeft e)).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have st := old.weaken test
  have hh := PRA.under test joint
  have J := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft hh))
  have safe₀ := Joint.guard J
  have geom' := Geometry.State.active (.conjRight (Proof.conjRight hh))
  have ok := valid.2
  cases t
  case bankSupply B t =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have key := Encode.join eb (Encode.ident (num t))
    have shape := Encode.cell 0 (Encode.tag 23 key) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.1.2 (Encode.tag 4 eb))
    have denied := memberBridge (presentAt same ok.2 (Encode.tag 8 (supplyQuote B t)))
    have safe := Atomic.bank (Inspect.lookup st.data (.conjRight safe₀) hit)
    exact Candidates.introduce (dispatchOutputs (PRA.under _ clr) (active.supply denied safe)
      (supply (b := t) st.data hh hit denied (Geometry.lookupBank st.data geom' hit)))
  case rowUp X t u =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ex := numeralEquation (Δ := test :: Δ) Encode.args X
    have key := Encode.join ex (Encode.join (Encode.ident (num t)) (Encode.ident (num u)))
    have shape := Encode.cell 0 (Encode.tag 25 key) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.1.1.2
      (Encode.tag 5 (Encode.join (Encode.ident (num t)) ex)))
    have denied := memberBridge (presentAt same ok.2 (Encode.tag 8 (supplyQuote X u)))
    have safe := Atomic.row (Inspect.lookup st.data (.conjRight safe₀) hit)
    exact Candidates.introduce (dispatchOutputs (PRA.under _ clr) (active.rowUp denied (Joint.diag J) (.conjRight safe))
      (rowUp (b := t) (c := u) st.data hh hit same ok.1.2 denied
        (Geometry.lookupRow st.data geom' hit)))
  all_goals exact more j path lt _ h valid leaf

end Seal.Full

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
