import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftRebuild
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

namespace Left
open Support.Check (rep)

/-- Both fields survive numerical copying as part of the frozen argument. -/
def positiveValue (x : Term n) := fst (Seal.Records.savedArg (lhs (rhs x)))
def positiveTree (x : Term n) := snd (Seal.Records.savedArg (lhs (rhs x)))
def positiveEnv (x : Term n) := ProofTree.Context.owner (positiveTree x)
def cutoffAt (k : Nat) (src : Row n) (x : Term n) :=
  Seal.Records.tick (snapshot k src.log src.board) (lhs (rhs x))

def priorProof (k : Nat) (N table log labels tape z x : Term n) (src : Row n) :=
  let u := pastAt k src x
  let j := cutoffAt k src x
  Formula.conj (Internal.lower (size tape) (.unary .succ j))
    (.conj (Travel.slot src.log j u)
      (.conj (certified k N table src.log u log labels (positiveEnv x) (matrixAt z)
        (positiveValue x) (positiveTree x))
        (MobilePair.Tree.ok k labels tape j (snapshot k src.log u) (positiveTree x))))

def unpack
    (bank : let v := Annotation.frame (note z)
      Proof Δ (Bank.result k N src.log table src.board log labels tape (size tape)
        (Exit.key v) (bodyOf v) (argsOf v) (ProofTree.Context.resume (note z)) x c)) :
    Proof Δ (.conj (.eq (positiveEnv x) (savedEnv k src tape x))
      (priorProof k N table log labels tape z x src)) := by
  have old := Proof.conjRight (Proof.conjRight bank)
  have info := Proof.conjRight (Proof.conjRight old)
  have data := Proof.conjRight info
  have yes := Proof.conjLeft data
  have owner := Parametric.ownerEq (Proof.conjLeft yes)
  have earlier := fromBank old
  exact .conjIntro owner (.conjIntro (.conjLeft old) (.conjIntro (.conjLeft earlier)
    (.conjIntro (.conjIntro (Parametric.relabel owner.symmEq (.refl _) (.refl _) (.conjLeft yes))
      (.conjRight yes)) (.conjRight data))))

def retarget (eq : Proof Δ (.eq w y))
    (h : Proof Δ (denialAt k N table log labels z x c y src dst)) :
    Proof Δ (denialAt k N table log labels z x c w src dst) := by
  have change : Proof Δ (.eq (refute k src z x c w) (refute k src z x c y)) :=
    mapTwo _ (.refl _) (mapTwo .pairCode (mapTwo .pairCode (.refl _) eq) (.refl _))
  have tree := Parametric.changeCert change
    (Parametric.relabel eq.symmEq (.refl _) (.refl _) (Proof.conjLeft h))
  exact .conjIntro tree (Service.Least.Initial.negativeGuards labels tree)

def usable (k : Nat) (N table log labels tape z x c : Term n) (src dst : Row n) :=
  Formula.conj (priorProof k N table log labels tape z x src)
    (denialAt k N table log labels z x c (positiveEnv x) src dst)

def useLaw (k : Nat) (policy : Program 3)
    (g i N table log labels tape z x c : Term n) :=
  let src := Batch.Mixed.now k policy g i
  let dst := Batch.Mixed.now k policy g (.unary .succ i)
  let v := Annotation.frame (note z)
  Formula.imp (Bank.result k N src.log table src.board log labels tape (size tape)
      (Exit.key v) (bodyOf v) (argsOf v) (ProofTree.Context.resume (note z)) x c)
    (.imp (denialAt k N table log labels z x c (savedEnv k src tape x) src dst)
      (usable k N table log labels tape z x c src dst))

def obtainBoth (k : Nat) (policy : Program 3) (g i N table log labels tape z x c : Term n) :
    Proof Δ (useLaw k policy g i N table log labels tape z x c) := by
  apply Proof.impIntro
  apply Proof.impIntro
  refine .conjIntro (.conjRight (unpack (c := c) (.logical (.premise (.succ .zero))))) ?_
  exact retarget (.conjLeft (unpack (N := N) (labels := labels) (table := table) (log := log)
    (tape := tape) (c := c) (z := z) (src := Batch.Mixed.now k policy g i) (k := k)
    (.logical (.premise (.succ .zero))))) (.logical (.premise .zero))

def useInPRA (k : Nat) (policy : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (useLaw k policy (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))) := by
  repeat apply Proof.allIntro
  exact obtainBoth _ _ _ _ _ _ _ _ _ _ _ _

end Left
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
