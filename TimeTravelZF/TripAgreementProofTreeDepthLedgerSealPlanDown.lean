import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanCalcCases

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
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

def labeledDraw (x k : Term n) (old : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
    (rows : Proof Δ (Context.checks N p s log w ctx xs cs))
    (E : Extends labels next) (E' : Extends (rise labels) (rise next))
    (len : Proof Δ (.eq (size next) (Support.clock (output N s x (.unary .succ k))))) :
    let amount := Term.unary .succ k
    Proof Δ (active next (Support.Check.Origin.next tape amount)
      N p (output N s x amount) log stack trees ctx xs cs) := by
  have A := Proof.conjLeft old
  have B := Proof.conjRight A
  have C := Proof.conjRight old
  have J := Proof.conjLeft A
  have G := Proof.conjLeft (Joint.guard J)
  have L := Ledger.State.advance (Joint.book J) x _ E' len G rows
  exact .conjIntro (.conjIntro
    (.conjIntro (Guard.advance _ _ (Joint.guard J) rows) (.conjIntro (Joint.sound J) L))
    (.conjIntro (Physical.State.advance (.conjLeft B) _ _ G rows)
      (SetLog.draw _ _ E (.conjRight B))))
    (.conjIntro (Seal.State.advance (.conjLeft C) (Joint.book J) G _ _ E' (blankRise _ _)
      (Support.Check.Origin.nextSize _ _ _ (Seal.State.sync (.conjLeft C))) rows)
      (Pages.draw (.conjRight C) _ _ E E' len))

def bankMember (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (activeOk : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
    (target : Proof Δ (mem ctx (tagTerm 4 a))) (hit : Proof Δ (mem ctx (joinCode 1 b a)))
    (denied : Proof Δ (mem ctx (neg (tagTerm 11 (Row.atZero b))))) :
    let x := Exit.get ctx xs (joinCode 1 b a)
    let f := (tagTerm 11 (Row.atZero b))
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) (Row.bankTree w b x)
    Proof Δ (completeAt labels tape N p s log stack trees (pick ctx ann (neg f))
      (pick ctx refs (neg f)) (.unary (rowValue false) x) out) := by
  have J := Proof.conjLeft (Proof.conjLeft activeOk)
  have book := Joint.book J
  have top := Facts.lookupBank old (Ledger.State.active book) target
  have h := Member.bankRead (Proof.conjRight top) (Facts.lookupMember old (Ledger.State.active book) hit)
  exact finishInstance activeOk old denied (Row.bankValid _)
    (Ledger.bankMember old (Joint.guard J) (Joint.sound J) book target hit denied)
    (bankTree h)
    (Physical.number (Physical.leaf (by decide) (Physical.other (by decide) (by decide) (by decide))))
    (Tree.number (Tree.leaf (by decide) (inactive (j := 1) (by decide))))

def rowDown {c : Num} (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (activeOk : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
    (target : Proof Δ (mem ctx (joinCode 5 (val (num c)) a)))
    (hit : Proof Δ (mem ctx (joinCode 1 b a)))
    (denied : Proof Δ (mem ctx (neg (tagTerm 11 (joinCode 9 (Row.below (val (num c))) (Row.atZero b)))))) :
    let x := Exit.get ctx xs (joinCode 1 b a)
    let f := (tagTerm 11 (joinCode 9 (Row.below (val (num c))) (Row.atZero b)))
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) (Row.downTree w b (val (num c)) x)
    Proof Δ (completeAt labels tape N p s log stack trees (pick ctx ann (neg f))
      (pick ctx refs (neg f)) (.unary (rowValue true) x) out) := by
  have J := Proof.conjLeft (Proof.conjLeft activeOk)
  have book := Joint.book J
  have top := Facts.lookupRow (c := c) old (Ledger.State.active book) target
  have h := Member.rowRead (Subject.tag top) (Facts.lookupMember old (Ledger.State.active book) hit)
  exact finishInstance activeOk old denied (Row.downValid _)
    (Ledger.rowDown (c := c) old (Joint.guard J) (Joint.sound J) book target hit denied)
    (downTree _ (.conjLeft h))
    (Physical.number (Physical.combine (Physical.leaf (by decide) (Physical.other (by decide) (by decide) (by decide)))
      (Physical.leaf (by decide) (Physical.other (by decide) (by decide) (by decide)))))
    (Tree.number (Tree.combine (Tree.leaf (by decide) (inactive (j := 1) (by decide)))
      (Tree.leaf (by decide) (inactive (j := 1) (by decide)))))

def rowCases (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (resume : ∀ {F G : Formula n}, Next (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Handler (G :: F :: Δ) driver gate p i R)
    (more : FurtherCases Δ x ctx w R) : OpenCases Δ x ctx w R := by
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
    exact .impIntro (dispatch (active.direct (Row.dispatch _ _ _ _ _ _ _ _ _ (Or.inl rfl))
      (Row.send22 (.numeral B) (.numeral X) ctx w xs) hit (Row.bankValid _))
      (bankMember st.data hh top mem₁ hit) resume special)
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
    exact .impIntro (dispatch (active.direct (Row.dispatch _ _ _ _ _ _ _ _ _ (Or.inr (Or.inl rfl)))
      (Row.send24 (.numeral X) (.numeral Y) (val (num t)) ctx w xs) hit
      (Row.downValid _))
      (rowDown (c := t) st.data hh top mem₁ hit) resume special)
  all_goals exact more j path lt _ h valid leaf

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
