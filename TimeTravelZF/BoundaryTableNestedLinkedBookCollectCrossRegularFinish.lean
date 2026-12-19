import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossRegularFunds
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
namespace Refill
open Service.Regular.Refill
open Seal.Regular (goal memberFormula memberTree depsCtx stash question)
open Seal.Regular.Gate (firstRep)
open Path.Retain
def atSecond (old : Proof Δ (Vault.aligned k labels tape s depsCtx (stash d m) (pairTrees a y d c m))) :
    Proof Δ (condition k labels tape s y a m) := by
  have slot : Proof Δ (Travel.slot depsCtx .one memberFormula) :=
    Track.behind _ (lookupFirst _ _)
  have inside := Grid.inside slot
  have eq : Proof Δ (.eq (Env.get (pairTrees a y d c m) .one) (memberTree a y m)) :=
    (Env.next _ _ .zero).eqTrans (Env.first _ _)
  have row := Inputs.change (.refl _) (.refl _) eq (Inputs.atRow old inside)
  have ok := (Vault.testEq _ _ _ _ _ _ _).symmEq.eqTrans row
  have lit : Proof Δ (Nested.tree 0 .zero .zero .zero .zero s .zero .zero
      (Seal.Regular.frame a y) (joinCode 1 .one .zero) m (memberTree a y m)) :=
    Parametric.make (.conjIntro (Nested.positive (by decide)) (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (inactive (by decide)))))
  have reps := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) (Seal.Regular.frame a y)))
  have left := (Env.readMap reps .one).eqTrans ((Env.next _ _ .zero).eqTrans (Env.first _ _))
  have right := (Env.readMap reps .zero).eqTrans (Env.first _ _)
  exact literal lit ok left right

def finished (k : Nat) (N table log shelf labels tape a y d c m : Term n) (src dst : Row n) :=
  let w := Seal.Regular.frame a y
  let xs := stash d m
  let cs := pairTrees a y d c m
  let L := padLabels labels 2
  let H := padLabels tape 2
  let next := Cutting.extended k N .zero question .zero log w xs depsCtx src
  let z := Cutting.cert k N .zero question .zero log w xs depsCtx src
  let x := Cutting.value k N .zero .zero w xs src
  Formula.conj (finance k L H N dst.log table next)
    (.conj (Scan.holds k L H dst.log next (snoc shelf cs))
      (Vault.checked k L H (snapshot k dst.log dst.board) w (TreeScan.push goal depsCtx)
        (TreeScan.push (argument y m x) xs)
        (TreeScan.push (Service.Regular.Refill.witness w y m x z) cs)))

def finish
    (move : Proof Δ (Batch.Mixed.pairResult k policy (SourceBudget.input k A) i))
    (len : Proof Δ (.eq (size labels) (size (Batch.Mixed.now k policy (SourceBudget.input k A) i).log)))
    (store : let g := SourceBudget.input k A
             Proof Δ (Store.holds k (header g).budget table (Batch.Mixed.now k policy g i).log log shelf))
    (book : Proof Δ (Book.holds k labels (Batch.Mixed.now k policy (SourceBudget.input k A) i).log log shelf))
    (cells : Proof Δ (Scan.holds k labels tape (Batch.Mixed.now k policy (SourceBudget.input k A) i).log log shelf))
    (ready : let g := SourceBudget.input k A
             let r := Batch.Mixed.now k policy g i
             Proof Δ (Synthesis.ready k (header g).budget table r.log r.board log (size log)
               (Seal.Regular.frame a y) depsCtx (stash d m) (pairTrees a y d c m) labels))
    (rows : let r := Batch.Mixed.now k policy (SourceBudget.input k A) i
            Proof Δ (Vault.checked k labels tape (snapshot k r.log r.board)
              (Seal.Regular.frame a y) depsCtx (stash d m) (pairTrees a y d c m)))
    (denial : Proof Δ (allowed k (repack (Cert.pointer c))))
    (cand : let g := SourceBudget.input k A
            Proof Δ (Regularity.candidate k (header g).budget (Batch.Mixed.now k policy g i).board y))
    (past : let g := SourceBudget.input k A
            Proof Δ (finance k labels tape (header g).budget (Batch.Mixed.now k policy g i).log table log)) :
    let g := SourceBudget.input k A
    Proof Δ (finished k (header g).budget table log shelf labels tape a y d c m
      (Batch.Mixed.now k policy g i) (Batch.Mixed.now k policy g (.unary .succ i))) := by
  let g := SourceBudget.input k A
  let N := (header g).budget
  let src := Batch.Mixed.now k policy g i
  let dst := Batch.Mixed.now k policy g (.unary .succ i)
  have pass := Inputs.previous (Proof.conjLeft move)
  have state := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached pass))
  have track : Proof Δ (Unary.tracking k N table src.log src.board log (size log) labels
      (Seal.Regular.frame a y) depsCtx (stash d m) (pairTrees a y d c m)) :=
    .conjIntro state (.conjIntro (Clocked.reached pass)
      (.conjIntro len (.conjIntro (.conjLeft ready) (.conjLeft (.conjRight ready)))))
  have saved := saveRows move len (.conjRight state) store book cells track rows
  have out := Unary.carried move len (Proof.conjLeft ready) (Proof.conjLeft (Proof.conjRight ready))
  let b := debit src.board
  let u := Series.body k N src.log b .zero 1
  let p := Series.logAt k N src.log b .zero 1
  have board := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight move)))
  have diag := afterDiagonal (k := k) (N := N) (p := p) (b := u) (c := .one) (i := .zero) (f := .one)
    (e := .binary (Machine.upperEdges k) u .zero) (Supply.archive k dst.log) board
  have mem := Service.Regular.Refill.extract (a := a) (y := y) (c := c) (d := d) (m := m) (.conjRight out)
  have self := Color.Checked.read diag (Proof.conjLeft (Proof.conjLeft mem))
  have lit := atSecond (a := a) (y := y) (c := c) (d := d) (m := m) (.conjLeft (.conjRight saved))
  have fresh := Service.Regular.Refill.admit (src := src) log a d m cand
  exact .conjIntro (advanceFunds move track cand past a d m)
    (.conjIntro (.conjLeft saved) (combined _ denial lit self (ticket fresh)))
end Refill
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
