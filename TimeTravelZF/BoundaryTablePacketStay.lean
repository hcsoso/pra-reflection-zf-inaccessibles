import TimeTravelZF.BoundaryTablePacketPhysicalRows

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

namespace PacketStay
variable (op : Program 2)
open Context (owner)
open Move (proofAt)
variable {dst : Term n}

def sourceAt (labels N p s log c : Term n) :=
  Formula.conj (Parametric.valid op N p s log (owner c) (Move.form c) (proofAt c) c)
    (.conj (Stay.synced labels s) (TreeCheck.ok labels s c))
def claim (labels next N p s log dst c : Term n) :=
  Formula.imp (sourceAt op labels N p s log c) (TreeCheck.ok next dst c)
def schema : Formula 8 := claim op (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)
theorem free : QuantifierFree (schema op) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _
theorem inst (labels next N p s log dst c : Term n) :
    (schema op).subst (Stay.values labels next N p s log dst c) = claim op labels next N p s log dst c := by
  simp only [schema,claim,sourceAt,owner,Move.form,proofAt,Parametric.valid,child,ProofTree.stamp,Cert.header,pointer,
    details,node,TreeCheck.ok,TreeCheck.value,Parametric.value,config,lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,
    Stay.synced,Support.clock,Color.Picture.all,Entries.allAt,Inputs.passes,Inputs.bad,dots,size,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst]
  all_goals rfl

def test : Program 2 := .comp (Test.code (schema op)) Stay.fields
def below (labels next N p s log dst i : Term n) := Inputs.passes (test op) i (Stay.params labels next N p s log dst)

open Path.Copy (L)
def testEq (labels next N p s log dst c : Term n) :
    Proof Δ (.eq (.binary (test op) c (Stay.params labels next N p s log dst))
      (.app (Test.code (schema op)) (Stay.values labels next N p s log dst c))) := by
  let ts := Path.binaryArgs c (Stay.params labels next N p s log dst)
  have a : Proof Δ (.eq (.app (.proj 0) ts) c) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (Stay.params labels next N p s log dst)) := .equation (.proj 1 ts)
  have z := Path.Copy.R b
  have env := L z
  have tail := Path.Copy.R env
  refine Proof.replaceArgs (f := Test.code (schema op)) (xs := argumentTerms ts Stay.fields)
    (ys := Stay.values labels next N p s log dst c) (.equation (.comp _ Stay.fields ts)) ?_
  exact consEq (L (L b)) (consEq (Path.Copy.R (L b)) (consEq (L env) (consEq (L tail)
    (consEq (L (Path.Copy.R tail)) (consEq (Path.Copy.R (Path.Copy.R tail))
      (consEq (Path.Copy.R z) (consEq a (fun j => Fin.elim0 j))))))))

variable {op : Program 2}

def readGuard (tree : Proof Δ (Parametric.valid op N p s log y f x c)) (guard : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.check labels s y f x (TreeCheck.value labels s (lhs c)) (TreeCheck.value labels s (rhs c))) := by
  have e := (mapTwo (paramCourse TreeCheck.step) (Proof.conjLeft tree).symmEq (.refl (pair labels s))).eqTrans guard
  rw [← TreeCheck.inst]
  exact (Test.correct _ TreeCheck.free).take ((TreeCheck.equation _ _ _ _ _ _ _ _).symmEq.eqTrans e)

def earlier (ih : Proof Δ (below op labels next N p s log dst i))
    (lt : Proof Δ (Internal.lower i (.unary .succ c))) (old : Proof Δ (Parametric.valid op N p s log y f x c))
    (sync : Proof Δ (Stay.synced labels s)) (ok : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.ok next dst c) := by
  have law := (Test.correct _ (free op)).take
    ((testEq op labels next N p s log dst c).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at law
  exact .impElim law (.conjIntro (Parametric.canonical old) (.conjIntro sync ok))

def step (D : Stay.Prefix s dst) (E : Extends labels next) (ih : Proof Δ (below op labels next N p s log dst c))
    (old : Proof Δ (Parametric.valid op N p s log y f x c)) (sync : Proof Δ (Stay.synced labels s)) (ok : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.ok next dst c) := by
  have shape := Proof.conjLeft old
  have left := replaceBound shape.symmEq (.refl _) (leftSmaller _ _ _)
  have right := replaceBound shape.symmEq (.refl _) (rightSmaller _ _ _)
  have src := Proof.conjRight (Parametric.read old)
  have chk := readGuard old ok
  have branches := Proof.conjRight chk
  refine (mapTwo (paramCourse TreeCheck.step) shape (.refl (pair next dst))).eqTrans
    (TreeCheck.make _ _ (.conjIntro (Stay.entry D E sync (.conjLeft chk))
      (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))))
  · let P := Formula.eq (hd f) (.numeral 9)
    have kids := Proof.conjRight (Proof.impElim (PRA.under P (Proof.conjLeft src)) assumeEq)
    have both := Proof.impElim (PRA.under P (Proof.conjLeft branches)) assumeEq
    exact .conjIntro (earlier (PRA.under P ih) (PRA.under P left) (.conjLeft kids) (PRA.under P sync) (.conjLeft both))
      (earlier (PRA.under P ih) (PRA.under P right) (.conjRight kids) (PRA.under P sync) (.conjRight both))
  · let P := Formula.eq (hd f) (.numeral 10)
    have kid := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight src))) assumeEq
    exact earlier (PRA.under P ih) (PRA.under P left) (.conjRight (.conjRight kid)) (PRA.under P sync)
      (.impElim (PRA.under P (.conjLeft (.conjRight branches))) assumeEq)
  · let P := Formula.eq (hd f) (.numeral 11)
    have kid := Proof.impElim (PRA.under P (Proof.conjRight (Proof.conjRight src))) assumeEq
    exact earlier (PRA.under P ih) (PRA.under P left) (.conjRight kid) (PRA.under P sync)
      (.impElim (PRA.under P (.conjRight (.conjRight branches))) assumeEq)

def advance (D : Stay.Prefix s dst) (E : Extends labels next) (ih : Proof Δ (below op labels next N p s log dst i)) :
    Proof Δ (below op labels next N p s log dst (.unary .succ i)) := by
  let P := sourceAt op labels N p s log i
  have h := branchAssumption (Δ := Δ) P
  have law : Proof Δ (claim op labels next N p s log dst i) :=
    .impIntro (step D E (PRA.under P ih) (.conjLeft h) (.conjLeft (.conjRight h)) (.conjRight (.conjRight h)))
  rw [← inst] at law
  exact (Inputs.yes ((testEq op _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free op)).give law))).eqTrans ih

variable (D : Stay.Prefix (rise s) (rise dst)) (E : Extends (rise labels) (rise next))
include D E

def all (i : Term n) : Proof Δ (below op labels next N p s log dst i) := by
  let e := Stay.params labels next N p s log dst
  let A := Inputs.passes (test op) (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty (test op) e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = Stay.params (rise labels) (rise next) (rise N) (rise p) (rise s) (rise log) (rise dst) := by
        simp only [e,Stay.params,Transport.params,config,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (advance D E (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def preserve (old : Proof Δ (Parametric.valid op N p s log y f x c)) (sync : Proof Δ (Stay.synced labels s)) (ok : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.ok next dst c) :=
  earlier (all D E (.unary .succ c)) (withinSelf _) old sync ok

def rows (old : Proof Δ (Parametric.Checked.checks op N p s log y ctx xs cs))
    (sync : Proof Δ (Stay.synced labels s)) (guard : Proof Δ (TreeCheck.aligned labels s ctx xs cs)) :
    Proof Δ (TreeCheck.aligned next dst ctx xs cs) := by
  refine Inputs.build (.conjLeft guard) (.conjLeft (.conjRight guard)) (.impIntro ?_)
  exact (TreeCheck.testEq _ _ _ _ _).eqTrans (preserve D E (.conjLeft (Parametric.Checked.take (Inputs.atRow (PRA.under _ old) assumeEq)))
    (PRA.under _ sync) ((TreeCheck.testEq _ _ _ _ _).symmEq.eqTrans (Inputs.atRow (PRA.under _ guard) assumeEq)))

end PacketStay
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
