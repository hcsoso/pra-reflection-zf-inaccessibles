import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastOffset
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
namespace Initial
open Ledger.Minimum (savedFrame question liftedGoal)
open Reindex

def carryRoof (flag : Term n)
    (pages : Proof Δ (.eq P (savedPage p b)))
    (board : Proof Δ (.eq B (Series.Dynamic.put k N p b flag)))
    (rows : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs)) :
    Proof Δ (Shelf.valid k N table P B log bound w ctx xs cs) :=
  Shelf.rows rows (fun h => Nested.change (PRA.under _ pages) (PRA.under _ board)
    (Nested.draw flag .zero .one (.binary (Machine.upperEdges k) b .zero) h))

def rootTrees (A : Aux.F) (w d c : Term n) :=
  TreeScan.push (rebuilt (liftedGoal A) d (Ledger.Minimum.frame w .zero) (Cert.pointer c)) .zero

def seedInput (k : Nat) (A : Aux.F) (N table p b log w d c : Term n) :=
  Formula.conj (.eq (Command.pointer b) .zero)
    (.conj (Env.live (width k b) (Env.obj w))
      (.conj (DiagonalRead.accepts (size (Env.obj (savedFrame .zero w))) (question A))
        (.conj (Internal.lower N (required (Ledger.Minimum.goal A)))
          (Shelf.entry k N table p b log (size log) w (Exit.neg (Ledger.Minimum.goal A)) d c))))

def seedStack (A : Aux.F) (h : Proof Δ (seedInput k A N table p b log w d c)) :
    Proof Δ (stackInput k A N table p b log w .zero .zero (TreeScan.push d .zero) (rootTrees A w d c)) := by
  have e := Proof.conjRight h
  have f := Proof.conjRight e
  have g := Proof.conjRight f
  have base := start A .zero (Proof.conjRight g)
  have first := carryRoof .zero (Series.Dynamic.initialPages k N p b)
    (Series.Dynamic.initialBoard k N p b) base
  have second := carryRoof .one (Series.Dynamic.nextPages k N p b .zero)
    (Series.Dynamic.nextBoard k N p b .zero) first
  exact .conjIntro (.conjLeft h) (.conjIntro (.conjLeft e)
    (.conjIntro (.conjLeft f) (.conjIntro (.conjLeft g) second)))

def nextLog (k : Nat) (A : Aux.F) (N p b log w i xs : Term n) :=
  newLog k N (Series.Dynamic.point k b i) (markAt k N p b i) (pivotAt k N p b i)
    (Batch.Roofs.tick p i) (clockAt k N p b i) log (savedFrame i w) xs (question A)
    (Ledger.Minimum.contextAt A i)

def nextValue (k : Nat) (N p b w i xs : Term n) :=
  token (Series.Dynamic.point k b i) (markAt k N p b i) (savedFrame i w) xs

def nextTrees (k : Nat) (A : Aux.F) (N p b log w i xs cs : Term n) :=
  let c := cert k N (Series.Dynamic.point k b i) (markAt k N p b i) (pivotAt k N p b i)
    (Batch.Roofs.tick p i) (clockAt k N p b i) log (savedFrame i w) xs (question A)
    (Ledger.Minimum.contextAt A i)
  enlarged A w i (.unary .succ i) cs (nextValue k N p b w i xs) c

def nextStack (k : Nat) (A : Aux.F) (N table p b log w i xs cs : Term n) :=
  stackInput k A N table p b (nextLog k A N p b log w i xs) w (.unary .succ i) (.unary .succ i)
    (Travel.snoc xs (nextValue k N p b w i xs)) (nextTrees k A N p b log w i xs cs)

def followStack (A : Aux.F)
    (h : Proof Δ (stackInput k A N table p b log w i i xs cs)) :
    Proof Δ (nextStack k A N table p b log w i xs cs) := by
  have formed := atOffset A .zero h
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight formed))
  have e := Proof.conjRight h
  have f := Proof.conjRight e
  have g := Proof.conjRight f
  have a := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) (savedFrame (.unary .succ i) w)))
  have z := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) (savedFrame i w)))
  have eq := mapOne Lists.size (a.eqTrans z.symmEq)
  have scope := (mapTwo DiagonalRead.widthTest eq (.refl (question A))).eqTrans (Proof.conjLeft f)
  have step := carryRoof .one (Series.Dynamic.nextPages k N p b (.unary .succ i))
    (Series.Dynamic.nextBoard k N p b (.unary .succ i)) rows
  exact .conjIntro (.conjLeft h) (.conjIntro (.conjLeft e)
    (.conjIntro scope (.conjIntro (.conjLeft g) step)))

def seedLaw (k : Nat) (A : Aux.F) (N table p b log w d c : Term n) :=
  Formula.imp (seedInput k A N table p b log w d c)
    (stackInput k A N table p b log w .zero .zero (TreeScan.push d .zero) (rootTrees A w d c))

def followLaw (k : Nat) (A : Aux.F) (N table p b log w i xs cs : Term n) :=
  Formula.imp (stackInput k A N table p b log w i i xs cs) (nextStack k A N table p b log w i xs cs)

def seedInPRA (k : Nat) (A : Aux.F) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (seedLaw k A (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (seedStack A (.logical (.premise .zero)))

def followInPRA (k : Nat) (A : Aux.F) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (followLaw k A (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (followStack A (.logical (.premise .zero)))

end Initial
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
