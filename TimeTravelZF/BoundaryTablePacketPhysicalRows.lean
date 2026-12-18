import TimeTravelZF.BoundaryTableNestedLinkedHeadRepeat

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

namespace PacketPhysicalRows
open PhysicalRows (Retains)
variable (op : Program 2)
open Context (owner)
open Move (proofAt)
variable {dst : Term n}

def sourceAt (N p s log c : Term n) :=
  Formula.conj (Parametric.valid op N p s log (owner c) (Move.form c) (proofAt c) c) (Physical.ok s c)
def claim (N p s log dst c : Term n) :=
  Formula.imp (sourceAt op N p s log c) (Physical.ok dst c)
def schema : Formula 6 := claim op (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
open Transport (params)
theorem free : QuantifierFree (schema op) :=
  .imp (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _)) (.eq _ _)
theorem inst (N p s log dst c : Term n) :
    (schema op).subst (Transport.values N p s log dst c) = claim op N p s log dst c := by
  simp only [schema,claim,sourceAt,owner,Move.form,proofAt,Parametric.valid,child,ProofTree.stamp,Cert.header,pointer,
    details,node,Physical.ok,Physical.value,Parametric.value,config,lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst]
  rfl

def test : Program 2 := .comp (Test.code (schema op)) Transport.fields
def below (N p s log dst i : Term n) := Inputs.passes (test op) i (params N p s log dst)

open Path.Copy (L R)
def testEq (N p s log dst c : Term n) :
    Proof Δ (.eq (.binary (test op) c (params N p s log dst))
      (.app (Test.code (schema op)) (Transport.values N p s log dst c))) := by
  let ts := Path.binaryArgs c (params N p s log dst)
  have a : Proof Δ (.eq (.app (.proj 0) ts) c) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (params N p s log dst)) := .equation (.proj 1 ts)
  have env := L b
  refine Proof.replaceArgs (f := Test.code (schema op)) (xs := argumentTerms ts Transport.fields)
    (ys := Transport.values N p s log dst c) (.equation (.comp _ Transport.fields ts)) ?_
  exact consEq (L env) (consEq (L (Path.Copy.R env)) (consEq (L (Path.Copy.R (Path.Copy.R env))) (consEq (Path.Copy.R (Path.Copy.R (Path.Copy.R env)))
    (consEq (Path.Copy.R b) (consEq a (fun j => Fin.elim0 j))))))

variable {op : Program 2}

def readGuard (tree : Proof Δ (Parametric.valid op N p s log y f x c))
    (guard : Proof Δ (Physical.ok s c)) :
    Proof Δ (Physical.check s y f (Physical.value s (TreeScan.lhs c))
      (Physical.value s (TreeScan.rhs c))) := by
  have e := (mapTwo (paramCourse Physical.step) (Proof.conjLeft tree).symmEq (.refl s)).eqTrans guard
  rw [← Physical.inst]
  exact (Test.correct _ Physical.free).take
    ((Physical.equation _ _ _ _ _ _ _).symmEq.eqTrans e)

def earlier (ih : Proof Δ (below op N p s log dst i))
    (lt : Proof Δ (Internal.lower i (.unary .succ c))) (old : Proof Δ (Parametric.valid op N p s log y f x c))
    (ok : Proof Δ (Physical.ok s c)) : Proof Δ (Physical.ok dst c) := by
  have law := (Test.correct _ (free op)).take
    ((testEq op N p s log dst c).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at law
  exact .impElim law (.conjIntro (Parametric.canonical old) ok)



def oneStep (D : Retains s dst) (ih : Proof Δ (below op N p s log dst c))
    (old : Proof Δ (Parametric.valid op N p s log y f x c)) (ok : Proof Δ (Physical.ok s c)) :
    Proof Δ (Physical.ok dst c) := by
  have shape := Proof.conjLeft old
  have left := replaceBound shape.symmEq (.refl _) (leftSmaller _ _ _)
  have right := replaceBound shape.symmEq (.refl _) (rightSmaller _ _ _)
  have src := Proof.conjRight (Parametric.read old)
  have chk := readGuard old ok
  have branches := Proof.conjRight chk
  refine (mapTwo (paramCourse Physical.step) shape (.refl dst)).eqTrans
    (Physical.make _ _ (.conjIntro (D (.conjLeft chk))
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

def advance (D : Retains s dst) (ih : Proof Δ (below op N p s log dst i)) :
    Proof Δ (below op N p s log dst (.unary .succ i)) := by
  let P := sourceAt op N p s log i
  have h := branchAssumption (Δ := Δ) P
  have law : Proof Δ (claim op N p s log dst i) :=
    .impIntro (oneStep D (PRA.under P ih) (.conjLeft h) (.conjRight h))
  rw [← inst] at law
  exact (Inputs.yes ((testEq op _ _ _ _ _ _).eqTrans ((Test.correct _ (free op)).give law))).eqTrans ih

def Raised (s dst : Term n) :=
  Retains (rise s) (rise dst)
variable (D : Raised s dst)
include D

def all (i : Term n) : Proof Δ (below op N p s log dst i) := by
  let e := params N p s log dst
  let A := Inputs.passes (test op) (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty (test op) e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = params (rise N) (rise p) (rise s) (rise log) (rise dst) := by
        simp only [e,Transport.params,config,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (advance D (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def preserve (old : Proof Δ (Parametric.valid op N p s log y f x c)) (ok : Proof Δ (Physical.ok s c)) :
    Proof Δ (Physical.ok dst c) :=
  earlier (all D (.unary .succ c)) (withinSelf _) old ok

def rows (old : Proof Δ (Parametric.Checked.checks op N p s log y ctx xs cs))
    (guard : Proof Δ (Physical.aligned s ctx xs cs)) :
    Proof Δ (Physical.aligned dst ctx xs cs) := by
  refine Inputs.build (.conjLeft guard) (.conjLeft (.conjRight guard)) (.impIntro ?_)
  exact (Physical.testEq _ _ _ _).eqTrans (preserve D (.conjLeft (Parametric.Checked.take (Inputs.atRow (PRA.under _ old) assumeEq)))
    ((Physical.testEq _ _ _ _).symmEq.eqTrans (Inputs.atRow (PRA.under _ guard) assumeEq)))

end PacketPhysicalRows
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
