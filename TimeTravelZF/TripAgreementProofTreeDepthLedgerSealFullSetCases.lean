import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullSource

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
namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

open Support.Check.Origin (leftHole rightHole colHole insertionTape collectionTape)
open TriggerDraw
open SetLog (withSets)

def OtherCases (Δ : List (Formula n)) (x ctx w : Term n) (R : Formula n) :=
  ∀ (j : Nat) (path : List Bool), j < 13 → ∀ z : Library.Site,
    Reach (startAt j) path z → z.Valid →
    (match z.tree with | .regular .. | .least .. => True | _ => False) →
    Proof Δ (.imp (.conj (.conj (.eq x (Library.address (j,path)))
      (Internal.lower (size (Env.obj w)) (.numeral z.objs))) (.eq (TreeScan.ctx x) ctx)) R)

def setCases (clr : Proof Δ (Clear.archive log)) (old : Running Δ driver (withSets gate) p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (resume : ∀ {F G : Formula n}, Next (G :: F :: Δ) driver (withSets gate) p i R)
    (special : ∀ {F G : Formula n}, Handler (G :: F :: Δ) driver (withSets gate) p i R)
    (more : OtherCases Δ x ctx w R) : DeferredCases Δ x ctx w R := by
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
    exact .impIntro (dispatchInsert (PRA.under _ clr) (st.change (eq.eqTrans shape)) (PRA.under _ joint)
      scope roof order no resume special)
  case collection A C =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have shape := Encode.cell 0 (Encode.tag 19 (Encode.join ea (syntaxEq C))) same Encode.zero Encode.zero
    have no := memberBridge (presentAt same ok.2 (Encode.tag 8 (collectKey A C)))
    have scope := scopeAt (C := C) (o := o+2) (of_decide_eq_true ok.1.2) (incBound (incBound width))
    have range : Proof (test :: Δ) (Inputs.inRange (Env.obj w) (.numeral A)) :=
      extendBound width (Raise.numeralLe (A+1) o (of_decide_eq_true ok.1.1))
    exact .impIntro (dispatchCollect (PRA.under _ clr) (st.change (eq.eqTrans shape)) (PRA.under _ joint)
      range scope no resume special)
  case regular => exact more j path lt _ h valid trivial
  case least => exact more j path lt _ h valid trivial
  all_goals contradiction

def withSetCases (clr : Proof Δ (Clear.state s log)) (old : Running Δ driver (withSets gate) p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (legacy : Proof Δ (.imp (provesAt Replace.scanner x ctx) R))
    (more : OtherCases Δ x ctx w R)
    (down : ∀ {F : Formula n}, Next (F :: Δ) driver (withSets gate) p i R)
    (resume : ∀ {F G : Formula n}, Next (G :: F :: Δ) driver (withSets gate) p i R)
    (special : ∀ {F G : Formula n}, Handler (G :: F :: Δ) driver (withSets gate) p i R)
    (branch : ∀ {F G H : Formula n}, Next (H :: G :: F :: Δ) driver (withSets gate) p i R)
    (trigger : ∀ {F G H : Formula n}, Handler (H :: G :: F :: Δ) driver (withSets gate) p i R) : Proof Δ R :=
  catalog clr old joint legacy (setCases (.conjRight clr) old joint resume special more) down resume special branch trigger

end Seal.Full
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
