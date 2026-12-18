import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastPass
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

namespace Service
namespace Least
namespace Drawing
open Reindex
open Initial.Journal (bookAt tokens proofsAt)
open Unary (tracking)
open Source.Quote (form)

def singleton {op : Program 2}
    (old : Proof Δ (Inputs.aligned op s (TreeScan.push f .zero) (TreeScan.push x .zero)
      (TreeScan.push c .zero))) :
    Proof Δ (Inputs.row op s f x c) :=
  Inputs.change (Env.first _ _) (Env.first _ _) (Env.first _ _)
    (Inputs.atRow old (Grid.inside (Color.Boards.first (.refl _))))

def liftOne (old : Proof Δ (verified k labels N table p b (snapshot k p b) log (size log) w f x c))
    (id : Proof Δ (Identity.state k p b)) (pos : Proof Δ (Inputs.inRange p .zero))
    (sync : Proof Δ (.eq (size labels) (size p))) :
    Proof Δ (tracking k N table p b log (size log) labels w
      (TreeScan.push f .zero) (TreeScan.push x .zero) (TreeScan.push c .zero)) := by
  have basic := Proof.conjLeft (Proof.conjRight old)
  exact .conjIntro id (.conjIntro pos (.conjIntro sync
    (.conjIntro (Shelf.insert (Shelf.empty _ _ _ _ _ _ _ _) (.conjLeft old))
      (.conjIntro (Ledger.Physical.add (Ledger.Physical.empty _) (.conjLeft basic))
        (TreeCheck.add (TreeCheck.empty _ _) (.conjRight basic))))))

def lowerOne (old : Proof Δ (verified k labels N table p b (snapshot k p b) log (size log) w f x c))
    (rows : Proof Δ (tracking k N table P B D (size D) L w
      (TreeScan.push f .zero) (TreeScan.push x .zero) (TreeScan.push c .zero))) :
    Proof Δ (verified k L N table P B (snapshot k P B) D (size D) w f x c) := by
  have both := Proof.conjRight (Proof.conjRight (Proof.conjRight rows))
  have tree := Proof.conjLeft (Parametric.Checked.take (singleton (Proof.conjLeft both)))
  have chk := Proof.conjRight both
  exact .conjIntro (Parametric.relabel (Parametric.ownerEq (.conjLeft old)) (.refl _) (.refl _) tree)
    (.conjIntro (.conjIntro
      ((Ledger.Physical.testEq _ _ _ _).symmEq.eqTrans (singleton (.conjLeft chk)))
      ((TreeCheck.testEq _ _ _ _ _).symmEq.eqTrans (singleton (.conjRight chk))))
      (.conjRight (.conjRight old)))

def preserveOne (A : Aux.F)
    (pre : Proof Δ (prepared k init emit decide scanner a i table labels log shelf))
    (eq : Proof Δ (effect k (strategy k init emit decide) (SourceBudget.input k a) i j))
    (old : let g := SourceBudget.input k a
           let src := Batch.Mixed.now k (strategy k init emit decide) g i
           Proof Δ (verified k labels (header g).budget table src.log src.board
             (snapshot k src.log src.board) log (size log) w f x c)) (ctx xs cs : Term n) :
    let g := SourceBudget.input k a
    let pol := strategy k init emit decide
    let src := Batch.Mixed.now k pol g i
    let dst := Batch.Mixed.now k pol g (.unary .succ i)
    let N := (header g).budget
    let t := dataAt k A N src.log src.board log shelf w ctx xs cs j
    Proof Δ (verified k (paddedAt labels j) N table dst.log dst.board (snapshot k dst.log dst.board)
      (bookAt t) (size (bookAt t)) w f x c) := by
  let g := SourceBudget.input k a
  let pol := strategy k init emit decide
  let src := Batch.Mixed.now k pol g i
  let N := (header g).budget
  let t := seed A log shelf w (pick A ctx xs) (pick A ctx cs)
  have clock := Proof.conjLeft (Proof.conjLeft pre)
  have pass := Proof.conjLeft clock
  have id := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached pass))
  have row := liftOne old id (Clocked.reached pass) (.conjLeft (.conjRight (.conjRight clock)))
  have start := Unary.charge row
  have initLog : Proof Δ (.eq (bookAt t) log) :=
    Annotation.head (Annotation.head (Proof.refl t))
  have root := moveTrack (.refl _) (.refl _) (.refl _) initLog start
  have final := Proof.impElim (across k A N table src.log (debit src.board) labels w t
    (.unary .succ j) _ _ _) root
  have data := Proof.conjLeft eq
  exact lowerOne old (moveTrack (.conjLeft data) (.conjLeft (.conjRight data)) (.refl _) (.refl _) final)

end Drawing
end Least
end Service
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
