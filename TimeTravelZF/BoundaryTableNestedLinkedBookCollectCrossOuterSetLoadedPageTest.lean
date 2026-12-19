import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectExpose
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

namespace Cross
namespace Vault
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Support.Check (rep)
open Collection.Service (modeCode modeEq)
variable {args vals certs origin : Term n} {other alternate : Program 3}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
open Shelf (liveTree returnedTree)
open Support.Check.Scope (argsOf bodyOf)
open Support.Check (chosen)
variable {tape : Term n} {ρ : Program 2}
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (returned)
open Annotation (consEq)
open Store (frameOf)
open Reindex

namespace Outer
namespace SetBirth
open Answer.Queue (decision)
open Branch (atBranch)
open Ledger
open Travel (snoc)
variable {next : Term n}

open Numeric
open Forward (tickets)
open Theory.Compile.TowerReplay (rules)

namespace Loaded
namespace Permit
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
set_option maxHeartbeats 900000
set_option pp.maxSteps 220

namespace PageTest
variable {op : Program 3}
open Annotation (consEq)

/-- A test on the address and its saved physical board. The table
already checks that this lookup is in range. -/
def atEntry (op : Program 3) (N p a : Term n) :=
  Formula.eq (.ternary op N (Env.get p (Saved.index a)) a) .one

def schema (op : Program 3) : Formula 6 :=
  atEntry op (.var 0) (.var 2) (Env.get (.var 3) (.var 5))

def test (op : Program 3) : Program 2 := .comp (Inputs.Test.code (schema op)) Store.fields

def holds (op : Program 3) (N p log : Term n) :=
  Inputs.passes (test op) (size log) (Store.params N .zero p log .zero)

theorem inst (op : Program 3) (N p log j : Term n) :
    (schema op).subst (Store.values N .zero p log .zero j) =
      atEntry op N p (Env.get log j) := by
  simp only [schema,atEntry,Saved.index,Travel.stamp,Env.get,fst,snd,Formula.subst,
    Term.subst_one,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst]
  rfl

def equation (op : Program 3) (N p log j : Term n) :
    Proof Δ (.eq (.binary (test op) j (Store.params N .zero p log .zero))
      (.app (Inputs.Test.code (schema op)) (Store.values N .zero p log .zero j))) := by
  let ts := Path.binaryArgs j (Store.params N .zero p log .zero)
  have a : Proof Δ (.eq (.app (.proj 0) ts) j) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (Store.params N .zero p log .zero)) := .equation (.proj 1 ts)
  have env := Path.Copy.L b
  refine Proof.replaceArgs (f := Inputs.Test.code (schema op)) (xs := argumentTerms ts Store.fields)
    (ys := Store.values N .zero p log .zero j) (.equation (.comp _ Store.fields ts)) ?_
  exact consEq (Path.Copy.L env) (consEq (Path.Copy.L (Path.Copy.R env))
    (consEq (Path.Copy.L (Path.Copy.R (Path.Copy.R env)))
      (consEq (Path.Copy.R (Path.Copy.R (Path.Copy.R env)))
        (consEq (Path.Copy.R b) (consEq a (fun j => Fin.elim0 j))))))

def read (old : Proof Δ (holds op N p log)) (hit : Proof Δ (Inputs.inRange log j)) :
    Proof Δ (atEntry op N p (Env.get log j)) := by
  rw [← inst]
  exact (Inputs.Test.correct _ (show QuantifierFree (schema op) from .eq _ _)).take
    ((equation op _ _ _ _).symmEq.eqTrans (Inputs.read old hit))

def accept (ok : Proof Δ (atEntry op N p (Env.get log j))) :
    Proof Δ (Inputs.ok (test op) j (Store.params N .zero p log .zero)) := by
  rw [← inst] at ok
  exact (equation _ _ _ _ _).eqTrans
    ((Inputs.Test.correct _ (show QuantifierFree (schema op) from .eq _ _)).give ok)

def empty (op : Program 3) (N p : Term n) : Proof Δ (holds op N p .zero) :=
  (mapTwo (Inputs.check (test op)) sizeNil (.refl _)).eqTrans (Inputs.empty _ _)

def write (e : Proof Δ (.eq b a)) (h : Proof Δ (atEntry op N p a)) :
    Proof Δ (atEntry op N p b) :=
  (mapThree op (.refl N) (mapTwo getDefault (.refl p) (Saved.indexCongr e)) e).eqTrans h

def append (old : Proof Δ (holds op N p log)) (tail : Proof Δ (atEntry op N p a)) :
    Proof Δ (holds op N p (Travel.snoc log a)) := by
  have prior : Proof Δ (Inputs.passes (test op) (size log)
      (Store.params N .zero p (Travel.snoc log a) .zero)) := by
    apply Inputs.certify
    apply Proof.impIntro
    exact accept (write (Inputs.value (Travel.Birth.keep a (Inputs.available assumeEq)))
      (read (PRA.under _ old) assumeEq))
  have last := write (Inputs.value (Travel.Birth.last log a)) tail
  exact (mapTwo (Inputs.check (test op)) (Travel.Birth.length log a) (.refl _)).eqTrans
    ((Inputs.yes (accept last)).eqTrans prior)

def grow (extension : ∀ {A : Formula n} {j x : Term n},
      Proof (A :: Δ) (Travel.slot p j x) → Proof (A :: Δ) (Travel.slot P j x))
    (store : Proof Δ (Store.holds k N table p log shelf))
    (old : Proof Δ (holds op N p log)) :
    Proof Δ (holds op N P log) := by
  have build : ∀ {A : Formula n} {j : Term n}, Proof (A :: Δ) (Inputs.inRange log j) →
      Proof (A :: Δ) (atEntry op N P (Env.get log j)) := by
    intro A j lt
    have data := Store.read (PRA.under A store) lt
    have hit := Inputs.available (Proof.conjLeft data)
    exact (mapThree op (.refl _) (Inputs.value (extension hit)) (.refl _)).eqTrans
      (read (PRA.under A old) lt)
  exact Inputs.certify (.impIntro (accept (build assumeEq)))

end PageTest

end Permit
end Loaded
end SetBirth
end Outer
end Vault
end Cross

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
