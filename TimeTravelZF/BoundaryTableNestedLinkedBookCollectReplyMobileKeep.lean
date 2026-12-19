import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyWeaken
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

namespace OrdinaryCall
variable {table frame deps ann kids : Term n}

open Annotation (keyDot markDot keyData markData counter)
open Travel.Funding (required depth demand)

namespace TableCopy

namespace Nested
open Track.Batch (baseAt packet images)
open Annotation (consEq)
variable {bound v₀ : Term n}

open Track.Batch (Directed)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (riseSaved)
variable {dst : Row n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

namespace Fresh
variable {shelf : Term n}
open Lowering

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.Positive.FirstCut (pairCommand pairEq)
variable {init : Program 1} {rest decide : Program 3} {one : Bool}

namespace Dispatch

namespace Decode
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (proofValue)

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutWidth)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control renaming recover → recoverCurrent
variable {scanner : Program 3}

namespace SourceLog

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutGrade)

namespace Schedule

namespace Controller
variable {emit : Program 3}

namespace Labels
open Transfer.Dest
open Cert.Vault.Special.Mixed (selectLive selectZero)
open Depth.Ledger
variable {labels : Term n}

namespace Active
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
open Nested.Right (moved projections renew)


namespace Edges
open Travel.Birth (boundedEdge)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge birthEdge chargeEdge)
open Ledger.Facts (pt)

namespace Source

namespace Selected
open Separate
open Support.Check.Origin (leftHole rightHole)

namespace Tail
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (leftGeometry riseReturned syncSaved)

namespace Book
open Store (ctxOf xsOf pageOf)

namespace Collection

namespace Replay
namespace SetReply
open Reindex
open Shelf (liveTree returnedTree)
open Support.Check.Origin (insMatrix colMatrix colHole)
open Support.Check.Scope (bodyOf argsOf)
variable {args vals certs origin : Term n} {fallback other alternate : Program 3}

namespace Ticket
variable {tape : Term n} {ρ : Program 2}
open Support.Check.Origin (label)

namespace MobilePair
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace Keep
open ProofTree.Move (proofAt)
variable {op : Program 2} {next more limit targetBoard : Term n}

def stay (P : Ledger.Stay.Prefix s targetBoard) (D : Track.Batch.Directed s targetBoard)
    (E : Ledger.Extends labels next) (T : Ledger.Extends tape more)
    (lt : Proof Δ (Internal.lower limit bound)) (sync : Proof Δ (Ledger.Stay.synced labels s))
    (facts : Proof Δ (Facts.entry labels s w f x)) (h : Proof Δ (MobilePair.entry k labels tape bound s w f x)) :
    Proof Δ (MobilePair.entry k next more limit targetBoard w f x) := by
  let A := Formula.eq (hd f) .one
  have pos := Proof.conjLeft (Proof.impElim (PRA.under A (Proof.conjLeft (Proof.conjRight facts))) assumeEq)
  have rel := Ledger.Stay.rel P pos
  have fit := Ledger.nameBound (PRA.under A (.conjLeft sync)) (PRA.under A (.conjRight sync)) pos
  have same := (Inputs.value (E (Inputs.available fit))).symmEq.eqTrans
    (mapTwo getDefault (.refl _) (Proof.conjRight rel))
  refine .impIntro (Seal.mapAt (.conjLeft rel) same (.impElim (PRA.under A h) assumeEq) ?_)
  intro B C old
  exact .conjIntro (Seal.extend T (PRA.under B (PRA.under C (PRA.under A lt)))
    (Seal.preserve P D (.conjLeft old))) (.conjRight old)

def ready (k : Nat) (labels tape bound limit s c : Term n) :=
  Formula.conj (Ledger.Stay.synced labels s) (.conj (Internal.lower limit bound) (Tree.ok k labels tape bound s c))

def sourceAt (k : Nat) (op : Program 2) (labels tape bound limit N p s log c : Term n) :=
  Formula.conj (Parametric.valid op N p s log (owner c) (ProofTree.Move.form c) (proofAt c) c)
    (.conj (ready k labels tape bound limit s c) (TreeCheck.ok labels s c))
def claim (k : Nat) (op : Program 2) (labels next tape bound more limit N p s log targetBoard c : Term n) :=
  Formula.imp (sourceAt k op labels tape bound limit N p s log c) (Tree.ok k next more limit targetBoard c)
def schema (k : Nat) (op : Program 2) : Formula 12 := claim k op (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11)
theorem free (k : Nat) (op : Program 2) : QuantifierFree (schema k op) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _
theorem inst (labels next tape bound more limit N p s log targetBoard c : Term n) :
    (schema k op).subst (Seal.Keep.values labels next tape bound more limit N p s log targetBoard c) = claim k op labels next tape bound more limit N p s log targetBoard c := by
  simp only [schema,claim,sourceAt,owner,ProofTree.Move.form,proofAt,Parametric.valid,ProofTree.child,ProofTree.stamp,Cert.header,Cert.pointer,
    Cert.details,TreeScan.node,ready,Internal.lower,Tree.ok,Tree.value,TreeCheck.ok,TreeCheck.value,Parametric.value,ProofTree.config,lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,
    Ledger.Stay.synced,Support.clock,Color.Picture.all,Entries.allAt,Inputs.passes,Inputs.bad,dots,size,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst]
  all_goals rfl

def test (k : Nat) (op : Program 2) : Program 2 := .comp (Test.code (schema k op)) Seal.Keep.fields
def below (k : Nat) (op : Program 2) (labels next tape bound more limit N p s log targetBoard i : Term n) := Inputs.passes (test k op) i (Seal.Keep.params labels next tape bound more limit N p s log targetBoard)


def testEq (labels next tape bound more limit N p s log targetBoard c : Term n) :
    Proof Δ (.eq (.binary (test k op) c (Seal.Keep.params labels next tape bound more limit N p s log targetBoard))
      (.app (Test.code (schema k op)) (Seal.Keep.values labels next tape bound more limit N p s log targetBoard c))) := by
  let ts := Path.binaryArgs c (Seal.Keep.params labels next tape bound more limit N p s log targetBoard)
  have a : Proof Δ (.eq (.app (.proj 0) ts) c) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (Seal.Keep.params labels next tape bound more limit N p s log targetBoard)) := .equation (.proj 1 ts)
  have z := Path.Copy.R b
  have env := Path.Copy.L z
  have tail := Path.Copy.R env
  refine Proof.replaceArgs (f := Test.code (schema k op)) (xs := argumentTerms ts Seal.Keep.fields)
    (ys := Seal.Keep.values labels next tape bound more limit N p s log targetBoard c) (.equation (.comp _ Seal.Keep.fields ts)) ?_
  have cfg := Path.Copy.L (Path.Copy.L b)
  have prev := Path.Copy.L (Path.Copy.R (Path.Copy.L b))
  have targetBoard := Path.Copy.R (Path.Copy.R (Path.Copy.L b))
  exact consEq (Path.Copy.L cfg) (consEq (Path.Copy.R cfg) (consEq (Path.Copy.L prev) (consEq (Path.Copy.R prev)
    (consEq (Path.Copy.L targetBoard) (consEq (Path.Copy.R targetBoard) (consEq (Path.Copy.L env) (consEq (Path.Copy.L tail)
    (consEq (Path.Copy.L (Path.Copy.R tail)) (consEq (Path.Copy.R (Path.Copy.R tail))
      (consEq (Path.Copy.R z) (consEq a (fun j => Fin.elim0 j))))))))))))

def earlier (ih : Proof Δ (below k op labels next tape bound more limit N p s log targetBoard i))
    (lt : Proof Δ (Internal.lower i (.unary .succ c))) (old : Proof Δ (Parametric.valid op N p s log y f x c))
    (sync : Proof Δ (ready k labels tape bound limit s c)) (ok : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (Tree.ok k next more limit targetBoard c) := by
  have law := (Test.correct _ (free k op)).take
    ((testEq (k := k) (op := op) labels next tape bound more limit N p s log targetBoard c).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at law
  exact .impElim law (.conjIntro (Parametric.canonical old) (.conjIntro sync ok))


def step (D : Ledger.Stay.Prefix s targetBoard) (B : Track.Batch.Directed s targetBoard) (E : Ledger.Extends labels next) (T : Ledger.Extends tape more) (ih : Proof Δ (below k op labels next tape bound more limit N p s log targetBoard c))
    (old : Proof Δ (Parametric.valid op N p s log y f x c)) (sync : Proof Δ (ready k labels tape bound limit s c)) (ok : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (Tree.ok k next more limit targetBoard c) := by
  have shape := Proof.conjLeft old
  have left := replaceBound shape.symmEq (.refl _) (leftSmaller _ _ _)
  have right := replaceBound shape.symmEq (.refl _) (rightSmaller _ _ _)
  have src := Proof.conjRight (Parametric.read old)
  have chk := Seal.ParamKeep.TreeRead old ok
  have branches := Proof.conjRight chk
  have new := Tree.read old (Proof.conjRight (Proof.conjRight sync))
  have sub := Proof.conjRight new
  have common := Proof.conjLeft sync
  have lt := Proof.conjLeft (Proof.conjRight sync)
  refine (mapTwo (paramCourse (Tree.step k)) shape (.refl (pair (pair next more) (pair limit targetBoard)))).eqTrans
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

def advance (D : Ledger.Stay.Prefix s targetBoard) (B : Track.Batch.Directed s targetBoard) (E : Ledger.Extends labels next) (T : Ledger.Extends tape more) (ih : Proof Δ (below k op labels next tape bound more limit N p s log targetBoard i)) :
    Proof Δ (below k op labels next tape bound more limit N p s log targetBoard (.unary .succ i)) := by
  let P := sourceAt k op labels tape bound limit N p s log i
  have h := branchAssumption (Δ := Δ) P
  have law : Proof Δ (claim k op labels next tape bound more limit N p s log targetBoard i) :=
    .impIntro (step D B E T (PRA.under P ih) (.conjLeft h) (.conjLeft (.conjRight h)) (.conjRight (.conjRight h)))
  rw [← inst] at law
  exact (Inputs.yes ((testEq (k := k) (op := op) _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free k op)).give law))).eqTrans ih

variable (D : Ledger.Stay.Prefix (rise s) (rise targetBoard)) (E : Ledger.Extends (rise labels) (rise next))
variable (B : Track.Batch.Directed (rise s) (rise targetBoard)) (T : Ledger.Extends (rise tape) (rise more))
include D E B T

def allTrees (i : Term n) : Proof Δ (below k op labels next tape bound more limit N p s log targetBoard i) := by
  let e := Seal.Keep.params labels next tape bound more limit N p s log targetBoard
  let A := Inputs.passes (test k op) (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty (test k op) e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = Seal.Keep.params (rise labels) (rise next) (rise tape) (rise bound) (rise more) (rise limit) (rise N) (rise p) (rise s) (rise log) (rise targetBoard) := by
        simp only [e,Seal.Keep.params,Depth.Transport.params,ProofTree.config,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (advance D B E T (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def preserve (old : Proof Δ (Parametric.valid op N p s log y f x c)) (sync : Proof Δ (ready k labels tape bound limit s c)) (ok : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (Tree.ok k next more limit targetBoard c) :=
  earlier (allTrees (k := k) (op := op) D E B T (.unary .succ c)) (withinSelf _) old sync ok

end Keep
end MobilePair
end Ticket
end SetReply
end Replay
end Collection

end Book

end Tail

end Selected

end Source

end Edges

end Active

end Labels

end Controller

end Schedule

end SourceLog

end Decode

end Dispatch

end Fresh
end Shelf
end Nested

end TableCopy
end OrdinaryCall
end Birth
end Opening
end Physical
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
