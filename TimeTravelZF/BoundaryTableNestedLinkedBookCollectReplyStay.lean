import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyRecover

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
namespace Seal.ParamKeep
variable {tape bound more limit : Term n}
variable {dst : Term n}

open Context (owner checks)
open Move (proofAt canonical)

variable {op : Program 2}
def TreeRead (tree : Proof Δ (Parametric.valid op N p s log y f x c)) (guard : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.check labels s y f x (TreeCheck.value labels s (lhs c)) (TreeCheck.value labels s (rhs c))) := by
  have e := (mapTwo (paramCourse TreeCheck.step) (Proof.conjLeft tree).symmEq (.refl (pair labels s))).eqTrans guard
  rw [← TreeCheck.inst]
  exact (Test.correct _ TreeCheck.free).take ((TreeCheck.equation _ _ _ _ _ _ _ _).symmEq.eqTrans e)

def SealTreeRead (tree : Proof Δ (Parametric.valid op N p s log y f x c)) (guard : Proof Δ (Tree.ok labels tape bound s c)) :
    Proof Δ (Tree.check labels tape bound s y f x (Tree.value labels tape bound s (lhs c)) (Tree.value labels tape bound s (rhs c))) := by
  have e := (mapTwo (paramCourse Tree.step) (Proof.conjLeft tree).symmEq (.refl (pair (pair labels tape) (pair bound s)))).eqTrans guard
  rw [← Tree.inst]
  exact (Test.correct _ Tree.free).take ((Tree.equation _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans e)

def sourceAt (op : Program 2) (labels tape bound limit N p s log c : Term n) :=
  Formula.conj (Parametric.valid op N p s log (owner c) (Move.form c) (proofAt c) c)
    (.conj (Seal.Keep.ready labels tape bound limit s c) (TreeCheck.ok labels s c))
def claim (op : Program 2) (labels next tape bound more limit N p s log dst c : Term n) :=
  Formula.imp (sourceAt op labels tape bound limit N p s log c) (Tree.ok next more limit dst c)
def schema (op : Program 2) : Formula 12 := claim op (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11)
theorem free (op : Program 2) : QuantifierFree (schema op) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _
theorem inst (labels next tape bound more limit N p s log dst c : Term n) :
    (schema op).subst (Seal.Keep.values labels next tape bound more limit N p s log dst c) = claim op labels next tape bound more limit N p s log dst c := by
  simp only [schema,claim,sourceAt,owner,Move.form,proofAt,Parametric.valid,child,ProofTree.stamp,Cert.header,pointer,
    details,node,Seal.Keep.ready,Internal.lower,Tree.ok,Tree.value,TreeCheck.ok,TreeCheck.value,Parametric.value,config,lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,
    Stay.synced,Support.clock,Color.Picture.all,Entries.allAt,Inputs.passes,Inputs.bad,dots,size,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst]
  all_goals rfl

def test (op : Program 2) : Program 2 := .comp (Test.code (schema op)) Seal.Keep.fields
def below (op : Program 2) (labels next tape bound more limit N p s log dst i : Term n) := Inputs.passes (test op) i (Seal.Keep.params labels next tape bound more limit N p s log dst)

open Path.Copy (L)
def testEq (labels next tape bound more limit N p s log dst c : Term n) :
    Proof Δ (.eq (.binary (test op) c (Seal.Keep.params labels next tape bound more limit N p s log dst))
      (.app (Test.code (schema op)) (Seal.Keep.values labels next tape bound more limit N p s log dst c))) := by
  let ts := Path.binaryArgs c (Seal.Keep.params labels next tape bound more limit N p s log dst)
  have a : Proof Δ (.eq (.app (.proj 0) ts) c) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (Seal.Keep.params labels next tape bound more limit N p s log dst)) := .equation (.proj 1 ts)
  have z := Path.Copy.R b
  have env := L z
  have tail := Path.Copy.R env
  refine Proof.replaceArgs (f := Test.code (schema op)) (xs := argumentTerms ts Seal.Keep.fields)
    (ys := Seal.Keep.values labels next tape bound more limit N p s log dst c) (.equation (.comp _ Seal.Keep.fields ts)) ?_
  have cfg := L (L b)
  have prev := L (Path.Copy.R (L b))
  have dst := Path.Copy.R (Path.Copy.R (L b))
  exact consEq (L cfg) (consEq (Path.Copy.R cfg) (consEq (L prev) (consEq (Path.Copy.R prev)
    (consEq (L dst) (consEq (Path.Copy.R dst) (consEq (L env) (consEq (L tail)
    (consEq (L (Path.Copy.R tail)) (consEq (Path.Copy.R (Path.Copy.R tail))
      (consEq (Path.Copy.R z) (consEq a (fun j => Fin.elim0 j))))))))))))

def earlier (ih : Proof Δ (below op labels next tape bound more limit N p s log dst i))
    (lt : Proof Δ (Internal.lower i (.unary .succ c))) (old : Proof Δ (Parametric.valid op N p s log y f x c))
    (sync : Proof Δ (Seal.Keep.ready labels tape bound limit s c)) (ok : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (Tree.ok next more limit dst c) := by
  have law := (Test.correct _ (free op)).take
    ((testEq (op := op) labels next tape bound more limit N p s log dst c).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at law
  exact .impElim law (.conjIntro (Parametric.canonical old) (.conjIntro sync ok))


def step (D : Stay.Prefix s dst) (B : Directed s dst) (E : Extends labels next) (T : Extends tape more) (ih : Proof Δ (below op labels next tape bound more limit N p s log dst c))
    (old : Proof Δ (Parametric.valid op N p s log y f x c)) (sync : Proof Δ (Seal.Keep.ready labels tape bound limit s c)) (ok : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (Tree.ok next more limit dst c) := by
  have shape := Proof.conjLeft old
  have left := replaceBound shape.symmEq (.refl _) (leftSmaller _ _ _)
  have right := replaceBound shape.symmEq (.refl _) (rightSmaller _ _ _)
  have src := Proof.conjRight (Parametric.read old)
  have chk := TreeRead old ok
  have branches := Proof.conjRight chk
  have new := SealTreeRead old (Proof.conjRight (Proof.conjRight sync))
  have sub := Proof.conjRight new
  have common := Proof.conjLeft sync
  have lt := Proof.conjLeft (Proof.conjRight sync)
  refine (mapTwo (paramCourse Tree.step) shape (.refl (pair (pair next more) (pair limit dst)))).eqTrans
    (Tree.make _ _ (.conjIntro
      (stay D B E T lt common (.conjLeft chk) (.conjLeft new))
      (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))))
  · let P := Formula.eq (hd f) (.numeral 9)
    have kids := Proof.conjRight (Proof.impElim (PRA.under P (Proof.conjLeft src)) assumeEq)
    have both := Proof.impElim (PRA.under P (Proof.conjLeft branches)) assumeEq
    have both₁ := Proof.impElim (PRA.under P (Proof.conjLeft sub)) assumeEq
    exact .conjIntro (earlier (PRA.under P ih) (PRA.under P left) (.conjLeft kids) (.conjIntro (PRA.under P common) (.conjIntro (PRA.under P lt) (.conjLeft both₁))) (.conjLeft both))
      (earlier (PRA.under P ih) (PRA.under P right) (.conjRight kids) (.conjIntro (PRA.under P common) (.conjIntro (PRA.under P lt) (.conjRight both₁))) (.conjRight both))
  · let P := Formula.eq (hd f) (.numeral 10)
    have kid := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight src))) assumeEq
    exact earlier (PRA.under P ih) (PRA.under P left) (.conjRight (.conjRight kid)) (.conjIntro (PRA.under P common)
      (.conjIntro (PRA.under P lt) (.impElim (PRA.under P (.conjLeft (.conjRight sub))) assumeEq)))
      (.impElim (PRA.under P (.conjLeft (.conjRight branches))) assumeEq)
  · let P := Formula.eq (hd f) (.numeral 11)
    have kid := Proof.impElim (PRA.under P (Proof.conjRight (Proof.conjRight src))) assumeEq
    exact earlier (PRA.under P ih) (PRA.under P left) (.conjRight kid) (.conjIntro (PRA.under P common)
      (.conjIntro (PRA.under P lt) (.impElim (PRA.under P (.conjRight (.conjRight sub))) assumeEq)))
      (.impElim (PRA.under P (.conjRight (.conjRight branches))) assumeEq)

def advance (D : Stay.Prefix s dst) (B : Directed s dst) (E : Extends labels next) (T : Extends tape more) (ih : Proof Δ (below op labels next tape bound more limit N p s log dst i)) :
    Proof Δ (below op labels next tape bound more limit N p s log dst (.unary .succ i)) := by
  let P := sourceAt op labels tape bound limit N p s log i
  have h := branchAssumption (Δ := Δ) P
  have law : Proof Δ (claim op labels next tape bound more limit N p s log dst i) :=
    .impIntro (step D B E T (PRA.under P ih) (.conjLeft h) (.conjLeft (.conjRight h)) (.conjRight (.conjRight h)))
  rw [← inst] at law
  exact (Inputs.yes ((testEq (op := op) _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free op)).give law))).eqTrans ih

variable (D : Stay.Prefix (rise s) (rise dst)) (E : Extends (rise labels) (rise next))
variable (B : Directed (rise s) (rise dst)) (T : Extends (rise tape) (rise more))
include D E B T

def allTrees (i : Term n) : Proof Δ (below op labels next tape bound more limit N p s log dst i) := by
  let e := Seal.Keep.params labels next tape bound more limit N p s log dst
  let A := Inputs.passes (test op) (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty (test op) e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = Seal.Keep.params (rise labels) (rise next) (rise tape) (rise bound) (rise more) (rise limit) (rise N) (rise p) (rise s) (rise log) (rise dst) := by
        simp only [e,Seal.Keep.params,Transport.params,config,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (advance D B E T (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def preserve (old : Proof Δ (Parametric.valid op N p s log y f x c)) (sync : Proof Δ (Seal.Keep.ready labels tape bound limit s c)) (ok : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (Tree.ok next more limit dst c) :=
  earlier (allTrees (op := op) D E B T (.unary .succ c)) (withinSelf _) old sync ok


end Seal.ParamKeep
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
