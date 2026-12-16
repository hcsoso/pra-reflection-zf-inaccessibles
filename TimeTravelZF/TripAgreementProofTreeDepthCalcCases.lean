import TimeTravelZF.TripAgreementProofTreeDepthCalcPred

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

def pending : Tree → Prop
  | .calculate .. | .rowEq .. | .predCases .. | .makeGap .. | .readGap .. => False
  | t => remaining t

def PendingCases (Δ : List (Formula n)) (x ctx w : Term n) (R : Formula n) :=
  ∀ (j : Nat) (path : List Bool), j < 13 → ∀ z : Library.Site,
    Reach (startAt j) path z → z.Valid → pending z.tree →
    Proof Δ (.imp (.conj (.conj (.eq x (Library.address (j,path)))
      (Internal.lower (size (Env.obj w)) (.numeral z.objs))) (.eq (TreeScan.ctx x) ctx)) R)

def Running.calcCases (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (resume : ∀ {F G : Formula n}, Proceed (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Trigger (G :: F :: Δ) driver gate p i R)
    (branch : ∀ {F G H : Formula n}, Proceed (H :: G :: F :: Δ) driver gate p i R)
    (trigger : ∀ {F G H : Formula n}, Trigger (H :: G :: F :: Δ) driver gate p i R)
    (more : PendingCases Δ x ctx w R) : RemainingCases Δ x ctx w R := by
  rintro j path lt ⟨t,o,m,Γ⟩ h valid leaf
  let test := Formula.conj (.conj (.eq x (Library.address (j,path)))
    (Internal.lower (size (Env.obj w)) (.numeral o))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft (Proof.conjLeft e)).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have st := old.weaken test
  have ok := valid.2
  cases t
  case calculate a b cert =>
    simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have key := Encode.join (Encode.ident (Δ := test :: Δ) (num a)) (Encode.ident (num b))
    have shape := Encode.cell 0 (Encode.tag 27 key) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 6 key)))
    exact .impIntro ((active.direct (Calc.dispatch _ _ _ _ _ _ _ _ _ (by decide))
      (Calc.send27 _ _ _ _ _) hit (Calc.plain (by decide))).resolve resume special)
  case rowEq a b X cert =>
    simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ex := numeralEquation (Δ := test :: Δ) Encode.args X
    have tail := Encode.join (Encode.ident (num b)) ex
    have shape := Encode.cell 0 (Encode.tag 29 (Encode.join (Encode.ident (num a)) tail))
      same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 5 tail)))
    exact .impIntro ((active.direct (Calc.dispatch _ _ _ _ _ _ _ _ _ (by decide))
      (Calc.send29 _ _ _ _ _ _) hit (Calc.plain (by decide))).resolve resume special)
  case predCases a =>
    simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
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
    refine .impIntro (Env.onList value ?_ ?_)
    · exact (((active.weaken _).direct (Calc.dispatch _ _ _ _ _ _ _ _ _ (by decide))
        (Calc.sendZero _ _ assumeEq) (PRA.under _ zero) (Calc.plain (by decide))).resolve branch trigger)
    · exact (((active.weaken _).direct (Calc.dispatch _ _ _ _ _ _ _ _ _ (by decide))
        (Calc.sendPred _ _ (branchAssumption _)) (PRA.under _ pos) (Calc.treeValid _)).resolve branch trigger)
  case makeGap a b =>
    simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have key := Encode.join (Encode.ident (Δ := test :: Δ) (num a)) (Encode.ident (num b))
    have shape := Encode.cell 0 (Encode.tag 31 key) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have one := Encode.tag (Δ := test :: Δ) 2 (Encode.tag 0 Encode.zero)
    have sum := Encode.tag 3 (Encode.join (Shift.quoted a).symmEq one)
    have body := Encode.tag 6 (Encode.join sum (Shift.quoted b).symmEq)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 11 body)))
    exact .impIntro ((active.direct (Calc.dispatch _ _ _ _ _ _ _ _ _ (by decide))
      (Calc.send31 _ _ _ _ _) hit (Calc.treeValid _)).resolve resume special)
  case readGap a b =>
    simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have key := Encode.join (Encode.ident (Δ := test :: Δ) (num a)) (Encode.ident (num b))
    have shape := Encode.cell 0 (Encode.tag 32 key) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 7 key)))
    exact .impIntro ((active.direct (Calc.dispatch _ _ _ _ _ _ _ _ _ (by decide))
      (Calc.send32 _ _ _ _ _) hit (Calc.plain (by decide))).resolve resume special)
  all_goals exact more j path lt _ h valid leaf

def Running.withCalc (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (guard : Proof Δ (Inspect.aligned s ctx xs cs))
    (diag : ∀ {F : Formula n}, Diagonal (F :: Δ) s)
    (legacy : Proof Δ (.imp (provesAt Replace.scanner x ctx) R))
    (more : PendingCases Δ x ctx w R)
    (down : ∀ {F : Formula n}, Proceed (F :: Δ) driver gate p i R)
    (resume : ∀ {F G : Formula n}, Proceed (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Trigger (G :: F :: Δ) driver gate p i R)
    (branch : ∀ {F G H : Formula n}, Proceed (H :: G :: F :: Δ) driver gate p i R)
    (trigger : ∀ {F G H : Formula n}, Trigger (H :: G :: F :: Δ) driver gate p i R) : Proof Δ R :=
  old.withSupply guard diag legacy (old.calcCases resume special branch trigger more) down resume special

def Running.calcLegal (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (guard : Proof Δ (Inspect.aligned s ctx xs cs))
    (diag : ∀ {F : Formula n}, Diagonal (F :: Δ) s)
    (legacy : Proof Δ (.imp (provesAt Replace.scanner x ctx)
      ((source driver).data.legalAt p (.unary .succ i))))
    (more : PendingCases Δ x ctx w ((source driver).data.legalAt p (.unary .succ i))) :
    Proof Δ ((source driver).data.legalAt p (.unary .succ i)) :=
  old.withCalc guard diag legacy more (proceedLegal _ _ _ _) (proceedLegal _ _ _ _) (triggerLegal _ _ _ _)
    (proceedLegal _ _ _ _) (triggerLegal _ _ _ _)
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
