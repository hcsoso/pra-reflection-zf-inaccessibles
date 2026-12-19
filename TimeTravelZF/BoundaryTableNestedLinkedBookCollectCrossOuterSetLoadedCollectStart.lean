import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedReceiveTree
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

open TreeScan.ClosedUse (form)
open Aux.Boundary (rawQ)
variable {args vals certs origin : Term n} {fallback : Program 3}

def singletonAfter
    (old : Proof Δ (packedRows k init rest decide scanner a i table log labels tape w shelf ctx xs cs))
    (pages : Proof Δ (.eq (Batch.Mixed.now k (Block.policyAt k init rest decide)
        (SourceBudget.input k a) j).log
      (Batch.Mixed.now k (Block.policyAt k init rest decide) (SourceBudget.input k a) i).log))
    (recs : Proof Δ (records (combined k) k init (Block.tickets k rest) (Block.updatesAt decide)
      scanner a j table log shelf labels))
    (book : Proof Δ (Book.current k init rest decide a j labels log shelf))
    (h : let g := SourceBudget.input k a
         let dst := Batch.Mixed.now k (Block.policyAt k init rest decide) g j
         Proof Δ (Loaded.valid k (header g).budget table dst.log dst.board log labels tape y f x c)) :
    Proof Δ (packedRows k init rest decide scanner a j table log labels tape y shelf
      (TreeScan.push f .zero) (TreeScan.push x .zero) (TreeScan.push c .zero)) := by
  have single := oneProof (x := x) (c := c) (f := f) (w := y) (labels := labels)
    (k := k) (table := table) (log := log) (N := (header (SourceBudget.input k a)).budget)
    (p := (Batch.Mixed.now k (Block.policyAt k init rest decide) (SourceBudget.input k a) j).log)
    (b := (Batch.Mixed.now k (Block.policyAt k init rest decide) (SourceBudget.input k a) j).board)
    (.conjIntro (.conjLeft h) (.conjLeft (.conjRight h)))
  have saved := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight
    (Proof.conjRight (Proof.conjLeft old)))))
  exact .conjIntro (.conjIntro recs (.conjIntro (.conjLeft single)
    (.conjIntro book (.conjIntro (.conjLeft (.conjRight single))
      (.conjIntro saved (.conjRight (.conjRight single)))))))
    (replaceRows old pages (checksForOne h))

namespace Collect
def question : Term n := tagTerm 10 (Exit.neg (form (rawQ 1 2 0)))

def unfoldAll : Proof Δ (.eq (form (matrix .collection)) (Exit.neg question)) := by
  let σ : Fin 2 → Term n := Fin.cases .zero (Fin.cases .zero Fin.elim0)
  let Q := rawQ 1 2 0
  have e : Proof Δ (.eq (form (.neg Q)) (Exit.neg (form Q))) :=
    fixedEq (xs := σ) (p := Source.Quote.form Q) 8 (.refl _)
  have outer : Proof Δ (.eq (form (matrix .collection)) (Exit.neg (form (.ex (.neg Q))))) :=
    fixedEq (xs := σ) (p := Source.Quote.form (.ex (.neg Q))) 8 (.refl _)
  exact outer.eqTrans (Higher.tag 8 ((existsEq _).eqTrans (Higher.tag 10 e)))

def start (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels tape w shelf args vals certs f origin : Term n) :=
  Formula.conj (waitingFor .collection k init rest fallback scanner a i table log labels w shelf args vals certs f origin)
    (Branch.guards k (Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback))
      a i table log labels tape w shelf args vals certs)

def received (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels tape w shelf args certs f origin : Term n) :=
  let N := (header (SourceBudget.input k a)).budget
  let x := valueAt k N args certs f
  let c := Shelf.returnedTree k N args certs f
  Formula.conj (opened .collection k init rest fallback scanner a i table log labels w shelf args certs f origin)
    (packedRows k init (Service.emitAt k rest) (Service.update k fallback) scanner a
      (.unary .succ i) table log labels tape (receiverFrame (note (selectedKey args certs f)) x)
      shelf (TreeScan.push (Exit.neg (Exit.neg question)) .zero) (TreeScan.push (rhs (rhs x)) .zero)
      (TreeScan.push (rhs (lhs c)) .zero))

def receive (h : Proof Δ (start k init rest fallback scanner a i table log labels tape w shelf args vals certs f origin)) :
    Proof Δ (received k init rest fallback scanner a i table log labels tape w shelf args certs f origin) := by
  have pre := Proof.conjLeft h
  have act := activate pre
  have pos := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight pre)))
  have denial := strengthen .collection (Proof.conjRight h) act pos
  have eq := Higher.tag 8 (unfoldAll (Δ := Δ))
  have landed := Proof.conjLeft (Proof.conjLeft act)
  have pages := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft landed)))
  have back := Proof.conjRight landed
  exact .conjIntro act (singletonAfter (w := w) (ctx := args) (xs := vals) (cs := certs)
    (.conjIntro (.conjLeft pre) (.conjRight h)) pages (.conjLeft back) (.conjLeft (.conjRight back))
    (Loaded.rename eq denial))

def receiveInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (
      .imp (start k init rest fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
        (received k init rest fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (receive (vals := .var 3) (.logical (.premise .zero)))

end Collect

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
