import TimeTravelZF.TripAgreementProofTreeDepthLedgerDispatch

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
variable {labels : Term n}

def sameEntry (e : Proof Δ (Context.equalEnv w y)) (h : Proof Δ (Facts.entry labels s y f x)) :
    Proof Δ (Facts.entry labels s w f x) := by
  have eq := (Proof.conjLeft e).symmEq
  have atR := mapTwo getDefault eq (Proof.refl (rhs f))
  have atL := mapTwo getDefault eq (Proof.refl (lhs f))
  have atT := mapTwo getDefault eq (Proof.refl (tl f))
  have num := Cert.Vault.Frozen.codeEq (Proof.conjRight e).symmEq (Proof.refl f)
  have prior := Proof.conjRight h
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))))
  · let P := Formula.eq (hd f) (.numeral 0)
    have p := Proof.impElim (PRA.under P (Proof.conjLeft h)) assumeEq
    exact Facts.transportEq (reflex s (PRA.under P atL)) (reflex s (PRA.under P atR))
      (replaceBound (.refl _) (mapOne .succ (PRA.under P atL)) (.conjLeft p))
      (replaceBound (.refl _) (mapOne .succ (PRA.under P atR)) (.conjLeft (.conjRight p))) p
  · let P := Formula.eq (hd f) (.numeral 1)
    have top := Proof.impElim (PRA.under P (Proof.conjLeft prior)) assumeEq
    exact .conjIntro (replaceBound (.refl _) (mapOne .succ (PRA.under P atR)) (.conjLeft top))
      (Facts.changeMember (PRA.under P atL) (PRA.under P atR) (.conjRight top))
  · let P := Formula.eq (hd f) (.numeral 3)
    have top := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight prior))) assumeEq
    exact .conjIntro (replaceBound (.refl _) (mapOne .succ (PRA.under P atT)) (.conjLeft top))
      ((Proof.conjLeft (reflex s (PRA.under P atT))).symmEq.eqTrans (.conjRight top))
  · let P := Formula.eq (hd f) (.numeral 4)
    have top := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight (Proof.conjRight prior)))) assumeEq
    exact .conjIntro (replaceBound (.refl _) (mapOne .succ (PRA.under P atT)) (.conjLeft top))
      (moveTag (reflex s (PRA.under P atT)) (.conjRight top))
  · let P := Formula.eq (hd f) (.numeral 5)
    exact Subject.change (PRA.under P atR) (.refl _) (PRA.under P (tailEqOf (tailEqOf num)))
      (.impElim (PRA.under P (.conjRight (.conjRight (.conjRight prior)))) assumeEq)

namespace Rebind
open Context (owner checks)
open Move (form proofAt canonical)

open Reframe (run)

def sourceAt (labels N p s log c : Term n) :=
  Formula.conj (valid N p s log (owner c) (Move.form c) (proofAt c) c) (TreeCheck.ok labels s c)
def claim (labels N p s log w c : Term n) :=
  Formula.imp (sourceAt labels N p s log c) (TreeCheck.ok labels s (run w c))
def schema : Formula 7 := claim (.var 6) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
theorem free : QuantifierFree schema :=
  .imp (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _)) (.eq _ _)
def values (labels N p s log w c : Term n) : Fin 7 → Term n :=
  Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases log (Fin.cases w (Fin.cases c (Fin.cases labels Fin.elim0))))))
theorem inst (labels N p s log w c : Term n) :
    schema.subst (values labels N p s log w c) = claim labels N p s log w c := by
  simp only [schema,claim,Reframe.run,sourceAt,owner,Move.form,proofAt,valid,child,ProofTree.stamp,Cert.header,pointer,
    details,node,TreeCheck.ok,TreeCheck.value,value,config,lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst]
  rfl

def params (labels N p s log w : Term n) := pair (config N p s log) (pair w labels)
def fields : Arguments 2 7 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let b := L (.proj 1)
  .cons (L b) (.cons (L (R b)) (.cons (L (R (R b))) (.cons (R (R (R b)))
    (.cons (L (R (.proj 1))) (.cons (.proj 0) (.cons (R (R (.proj 1))) .nil))))))
def test : Program 2 := .comp (Test.code schema) fields
def below (labels N p s log w i : Term n) := Inputs.passes test i (params labels N p s log w)

open Path.Copy (L R)
def testEq (labels N p s log w c : Term n) :
    Proof Δ (.eq (.binary test c (params labels N p s log w))
      (.app (Test.code schema) (values labels N p s log w c))) := by
  let ts := Path.binaryArgs c (params labels N p s log w)
  have a : Proof Δ (.eq (.app (.proj 0) ts) c) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (params labels N p s log w)) := .equation (.proj 1 ts)
  have env := L b
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ts fields)
    (ys := values labels N p s log w c) (.equation (.comp _ fields ts)) ?_
  exact consEq (L env) (consEq (L (Path.Copy.R env)) (consEq (L (Path.Copy.R (Path.Copy.R env))) (consEq (Path.Copy.R (Path.Copy.R (Path.Copy.R env)))
    (consEq (L (Path.Copy.R b)) (consEq a (consEq (Path.Copy.R (Path.Copy.R b)) (fun j => Fin.elim0 j)))))))

def earlier (ih : Proof Δ (below labels N p s log w i))
    (lt : Proof Δ (Internal.lower i (.unary .succ c))) (old : Proof Δ (valid N p s log y f x c))
    (ok : Proof Δ (TreeCheck.ok labels s c)) : Proof Δ (TreeCheck.ok labels s (run w c)) := by
  have law := (Test.correct _ free).take
    ((testEq labels N p s log w c).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at law
  exact .impElim law (.conjIntro (canonical old) ok)

def next (ih : Proof Δ (below labels N p s log w c))
    (old : Proof Δ (valid N p s log y f x c)) (ok : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.ok labels s (run w c)) := by
  have shape := Proof.conjLeft old
  have left := replaceBound shape.symmEq (.refl _) (leftSmaller _ _ _)
  have right := replaceBound shape.symmEq (.refl _) (rightSmaller _ _ _)
  have src := Proof.conjRight (ProofTree.read old)
  have chk := TreeCheck.read old ok
  have branches := Proof.conjRight chk
  refine (mapTwo (paramCourse TreeCheck.step) (Reframe.runEq w old) (.refl (pair labels s))).eqTrans
    (TreeCheck.make _ _ (.conjIntro (sameEntry (Reframe.agreesWith w y) (.conjLeft chk))
      (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))))
  · let P := Formula.eq (hd f) (.numeral 9)
    have kids := Proof.conjRight (Proof.impElim (PRA.under P (Proof.conjLeft src)) assumeEq)
    have both := Proof.impElim (PRA.under P (Proof.conjLeft branches)) assumeEq
    exact .conjIntro (earlier (PRA.under P ih) (PRA.under P left) (.conjLeft kids) (.conjLeft both))
      (earlier (PRA.under P ih) (PRA.under P right) (.conjRight kids) (.conjRight both))
  · let P := Formula.eq (hd f) (.numeral 10)
    have kid := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight src))) assumeEq
    exact earlier (PRA.under P ih) (PRA.under P left) (.conjRight (.conjRight kid))
      (.impElim (PRA.under P (.conjLeft (.conjRight branches))) assumeEq)
  · let P := Formula.eq (hd f) (.numeral 11)
    have kid := Proof.impElim (PRA.under P (Proof.conjRight (Proof.conjRight src))) assumeEq
    exact earlier (PRA.under P ih) (PRA.under P left) (.conjRight kid)
      (.impElim (PRA.under P (.conjRight (.conjRight branches))) assumeEq)

def advance (ih : Proof Δ (below labels N p s log w i)) :
    Proof Δ (below labels N p s log w (.unary .succ i)) := by
  let P := sourceAt labels N p s log i
  have h := branchAssumption (Δ := Δ) P
  have law : Proof Δ (claim labels N p s log w i) :=
    .impIntro (next (PRA.under P ih) (.conjLeft h) (.conjRight h))
  rw [← inst] at law
  exact (Inputs.yes ((testEq _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give law))).eqTrans ih

def all (i : Term n) : Proof Δ (below labels N p s log w i) := by
  let e := params labels N p s log w
  let A := Inputs.passes test (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty test e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = params (rise labels) (rise N) (rise p) (rise s) (rise log) (rise w) := by
        simp only [e,params,config,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (advance (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def preserve (old : Proof Δ (valid N p s log y f x c)) (ok : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.ok labels s (run w c)) :=
  earlier (all (.unary .succ c)) (withinSelf _) old ok

end Rebind
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
