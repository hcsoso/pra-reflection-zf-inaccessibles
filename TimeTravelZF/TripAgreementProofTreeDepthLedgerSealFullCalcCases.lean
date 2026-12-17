import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullArithmetic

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


def calcCases (clr : Proof Δ (Clear.archive log)) (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (resume : ∀ {F G : Formula n}, Next (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Handler (G :: F :: Δ) driver gate p i R)
    (branch : ∀ {F G H : Formula n}, Next (H :: G :: F :: Δ) driver gate p i R)
    (trigger : ∀ {F G H : Formula n}, Handler (H :: G :: F :: Δ) driver gate p i R)
    (more : PendingCases Δ x ctx w R) : RemainingCases Δ x ctx w R := by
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
    exact .impIntro (dispatch (PRA.under _ clr) (active.direct (Calc.dispatch _ _ _ _ _ _ _ _ _ (by decide))
      (Calc.send27 _ _ _ _ _) hit (Calc.plain (by decide)))
      (numericAtom st.data hh (.inl rfl) hit
        (Deep.calculate (a := a) (b := b) (e := cert) st.data ar same ok.1 hit)) resume special)
  case rowEq a b X cert =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ex := numeralEquation (Δ := test :: Δ) Encode.args X
    have tail := Encode.join (Encode.ident (num b)) ex
    have shape := Encode.cell 0 (Encode.tag 29 (Encode.join (Encode.ident (num a)) tail))
      same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 5 tail)))
    exact .impIntro (dispatch (PRA.under _ clr) (active.direct (Calc.dispatch _ _ _ _ _ _ _ _ _ (by decide))
      (Calc.send29 _ _ _ _ _ _) hit (Calc.plain (by decide)))
      (rowEq (a := a) (b := b) (e := cert) st.data hh same ok.1.2
        (memberBridge (presentAt same ok.1.1 (Encode.tag 5 (Encode.join (Encode.ident (num a)) ex)))) hit) resume special)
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
    refine .impIntro (Env.onList value ?_ ?_)
    · exact (dispatch (PRA.under _ (PRA.under _ clr)) ((active.weaken _).direct (Calc.dispatch _ _ _ _ _ _ _ _ _ (by decide))
        (Calc.sendZero _ _ assumeEq) (PRA.under _ zero) (Calc.plain (by decide)))
      (numericAtom (active.weaken _).data (PRA.under _ hh) (.inl rfl) (PRA.under _ zero)
          (Deep.zero (a := a) (active.weaken _).data (PRA.under _ ar) assumeEq (PRA.under _ zero))) branch trigger)
    · exact (dispatch (PRA.under _ (PRA.under _ clr)) ((active.weaken _).direct (Calc.dispatch _ _ _ _ _ _ _ _ _ (by decide))
        (Calc.sendPred _ _ (branchAssumption _)) (PRA.under _ pos) (Calc.treeValid _))
      (numericWitness (active.weaken _).data (PRA.under _ hh) _ (PRA.under _ pos)
          (Deep.pred (a := a) (active.weaken _).data (PRA.under _ ar) (branchAssumption _) (PRA.under _ pos))) branch trigger)
  case makeGap a b =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have key := Encode.join (Encode.ident (Δ := test :: Δ) (num a)) (Encode.ident (num b))
    have shape := Encode.cell 0 (Encode.tag 31 key) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have one := Encode.tag (Δ := test :: Δ) 2 (Encode.tag 0 Encode.zero)
    have sum := Encode.tag 3 (Encode.join (Shift.quoted a).symmEq one)
    have body := Encode.tag 6 (Encode.join sum (Shift.quoted b).symmEq)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 11 body)))
    exact .impIntro (dispatch (PRA.under _ clr) (active.direct (Calc.dispatch _ _ _ _ _ _ _ _ _ (by decide))
      (Calc.send31 _ _ _ _ _) hit (Calc.treeValid _))
      (numericWitness st.data hh _ hit (Deep.toGap (a := a) (b := b) st.data ar same ok.1.2 hit)) resume special)
  case readGap a b =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have key := Encode.join (Encode.ident (Δ := test :: Δ) (num a)) (Encode.ident (num b))
    have shape := Encode.cell 0 (Encode.tag 32 key) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 7 key)))
    exact .impIntro (dispatch (PRA.under _ clr) (active.direct (Calc.dispatch _ _ _ _ _ _ _ _ _ (by decide))
      (Calc.send32 _ _ _ _ _) hit (Calc.plain (by decide)))
      (numericAtom st.data hh (.inr rfl) hit (Deep.fromGap (a := a) (b := b) st.data ar same ok.1.2 hit)) resume special)
  all_goals exact more j path lt _ h valid leaf

end Seal.Full
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
