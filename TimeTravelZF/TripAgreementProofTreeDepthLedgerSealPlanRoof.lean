import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanBank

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

def toRoof (N g i : Term n) (live : Proof Δ (Rows.done s (Env.obj w) (Env.obj w) (Env.obj w))) :
    let v := Env.extended false w (plus (count s) .one)
    Proof Δ (boundedEdge (Reindex.board N g s) (Facts.pt v (plus i .one)) (Facts.pt v .zero)) := by
  let x := Anchor.index s g
  let u := loop N (mid N s x .one) .zero
  have e := loopNext (Δ := Δ) N (mid N s x .one) .zero
  have len : Proof Δ (.eq (count u) (plus (count s) .one)) :=
    (mapOne Lists.size (mapOne .leftCode (mapOne .rightCode (loopZero _ _)))).eqTrans
      ((growIns.widthEq .one (beginIns N s x .one)).eqTrans
        (mapTwo .add (mapOne Lists.size (prepareDots _ _ _ _)) (.refl _)))
  have len' := len.eqTrans ((addSucc _ .zero).eqTrans (mapOne .succ (addZero _)))
  have pos : Proof Δ (validAt (count u) (Facts.pt w i)) := by
    let d := Term.binary Lists.drop i (Env.obj w)
    refine Env.onList d ?_ ?_
    · exact replaceBound (PRA.under _ len'.symmEq) (mapOne .succ (Env.atSuffix assumeEq).symmEq)
        (incBound (withinOf (zeroAdd (count s))))
    · have lt := Grid.inside (cellSlot (PairRange.nonempty (branchAssumption (Δ := Δ) (nonzeroTerm d))).symmEq)
      exact replaceBound (PRA.under _ len'.symmEq) (.refl _)
        (withinNext (.conjLeft (Rows.recovered (PRA.under _ live) lt)))
  have ex := Proof.conjLeft (Env.extendEq (Δ := Δ) false w (plus (count s) .one))
  have succ := (addSucc (Δ := Δ) i .zero).eqTrans (mapOne .succ (addZero _))
  have left := (mapTwo getDefault ex succ).eqTrans (Env.next _ _ _)
  have right := (mapTwo getDefault ex (.refl .zero)).eqTrans ((Env.first _ _).eqTrans len.symmEq)
  exact .conjLeft (Bank.move e left right (Bank.next N pos))

def common (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (ok : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
    (live : Proof Δ (Rows.done s (Env.obj w) (Env.obj w) (Env.obj w)))
    (g : Term n) (denied : Proof Δ (mem ctx (neg (Multi.commonTarget a b)))) :
    let f := Multi.commonTarget a b
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) (roofProof w a b (count s))
    Proof Δ (completeAt (Support.Check.Origin.next labels .one) (Support.Check.Origin.next tape .one)
      N p (Reindex.board N g s) log stack trees t r (Multi.commonArg (count s)) out) := by
  have J := Proof.conjLeft (Proof.conjLeft ok)
  have post := draw (Anchor.index s g) .zero ok (Store.current old)
  exact finishInstance post (Store.advance (Anchor.index s g) .zero old) denied (roofValid _ _ _ _ _ _ _ _)
    (Ledger.common old (Joint.guard J) (Joint.sound J) (Joint.book J) g denied)
    (roofTree _ _ _ _ _ _ _)
    (Physical.object (Physical.combine
      (Physical.leaf (by decide) (Physical.other (by decide) (by decide) (by decide)))
      (Physical.combine
        (Physical.leaf (by decide) (Physical.order (toRoof N g a live)))
        (Physical.leaf (by decide) (Physical.order (toRoof N g b live))))))
    (Tree.object (Tree.combine (Tree.leaf (by decide) (inactive (j := 1) (by decide)))
      (Tree.combine (Tree.leaf (by decide) (inactive (j := 1) (by decide)))
        (Tree.leaf (by decide) (inactive (j := 1) (by decide))))))



def drawCases (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (resume : ∀ {F G : Formula n}, Next (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Handler (G :: F :: Δ) driver gate p i R)
    (more : OpenCases Δ x ctx w R) : Remaining Δ x ctx w R := by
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
    exact .impIntro (dispatch (active.common hit) (common st.data hh st.live g hit) resume special)
  case bankExists =>
    simp only [Aux.Tree.check,containsAt_iff] at ok
    have shape := Encode.cell 0 (Encode.tag 21 Encode.zero) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok (Encode.tag 8 (Encode.tag 10 (Encode.tag 4 Encode.zero))))
    exact .impIntro (dispatch (active.bank hit) (newBank st.data hh g hit) resume special)
  all_goals exact more j path lt _ h valid leaf

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
