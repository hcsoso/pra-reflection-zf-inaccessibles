import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRecords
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

def extendsSeven (labels : Term n) : Ledger.Extends (rise labels) (rise (padLabels labels 7)) := by
  simp only [padLabels,Travel.snoc,TreeScan.push,rise,Term.rename_binary,Term.rename_zero]
  intro Γ i x h
  exact padKeep 7 h

def historyAt (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx cs : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 4 i)
  let out := logAt k init rest decide a i pc x log w
  let z := ticket x ctx cs
  Formula.conj (recordsAt k init rest decide scanner a i table pc x log labels w shelf)
    (.conj (holds k (padLabels labels 7) dst.log out (Travel.snoc shelf .zero))
    (.conj (nonzeroTerm (Annotation.left (note z)))
      (callerAt k scanner a (header g).budget table (padLabels labels 7) out
        (Travel.snoc shelf .zero) z dst)))

def recoverHistory {next : Term n}
    (pre : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled Replace.rule scanner x ctx)) :
    Proof Δ (historyAt k init rest decide scanner a i table pc x log labels w shelf ctx cs) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let first := Batch.Mixed.now k pol g (.unary .succ i)
  let second := Batch.Mixed.now k pol g (Ordinary.bump 2 i)
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 4 i)
  let N := (header g).budget
  have old := Proof.conjLeft (Proof.conjLeft pre)
  have book := Proof.conjLeft (Proof.conjRight pre)
  have cur := Proof.conjLeft old
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight cur))
  have store := Proof.conjRight (Proof.conjRight old)
  have state := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached (Proof.conjLeft cur)))
  have path := run pre en
  have step := Proof.conjLeft path
  have post := Proof.conjLeft (Proof.conjRight path)
  have carried : Proof Δ (holds k (padLabels labels 7) dst.log log shelf) := by
    refine Book.grow ?_ (extendsSeven labels) len (.conjRight state) store book
    intro A j u slot
    have start := tripleSlot (src := src) (dst := first) (PRA.under A step) slot
    have left := pairSlot (PRA.under A (Proof.conjLeft post)) start
    have right := pairSlot (PRA.under A (Proof.conjLeft (Proof.conjRight post))) left
    have ret := Proof.conjRight (Proof.conjRight post)
    have pages := Proof.conjLeft (Proof.conjRight (Proof.conjRight ret))
    exact (mapTwo Lists.lookup (PRA.under A pages) (.refl j)).eqTrans right
  have full := addService N (Support.Check.Origin.colHole (firstArg x) (matrixAt x))
    second.log (debit second.board) pc (serviceFrame k src w x) (Proof.conjLeft store) carried
  have ready := records pre en
  have safe := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjLeft ready)))
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft pre)))
  have keys := Proof.impElim (Proof.impElim (checked a i table pc x log labels w shelf ctx xs cs next) pre) en
  have deny := Proof.conjRight (Proof.conjRight (Proof.conjLeft keys))
  have neg := Shelf.fromContext rows deny
  have hold := Proof.conjLeft (Proof.conjLeft (Proof.conjRight neg))
  exact .conjIntro ready (.conjIntro full (.conjIntro (.conjRight keys)
    (Selected.lookup (.conjRight ready) safe
      (Cert.Vault.Special.Mixed.laterHit _ (.conjLeft (.conjRight hold))))))

def historyLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  Formula.imp (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled Replace.rule scanner x ctx)
      (historyAt k init rest decide scanner a i table pc x log labels w shelf ctx cs))

def historyProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (historyLaw k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next) := by
  let P := live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next
  let E := TreeScan.enabled Replace.rule scanner x ctx
  have h : Proof (E :: P :: Δ) P := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (recoverHistory h (.logical (.premise .zero))))

def historyInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (historyLaw k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact historyProof _ _ _ _ _ _ _ _ _ _ _ _ _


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
