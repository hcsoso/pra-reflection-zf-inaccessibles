import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossBounded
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
namespace Answer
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
namespace Queue
open Left.Register (clock papers localData clauses)

def ordinaryOrService (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels shelf args certs f origin : Term n) :=
  let o := Driver.dispatch k
  let l := Driver.tailAt k rest
  let d := Driver.response k
  let c := decision k fallback
  let E := Call.requestAt k o l
  let D := Call.responseAt k d c
  let z := note (selectedKey args certs f)
  let reg := Call.regularResult k init o l d c scanner a i table log labels shelf args certs f origin
  let min := Service.Least.finished k Ledger.Minimum.Gate.catalog init E D scanner
    a i table log labels shelf args certs f origin
  Formula.conj (Book.passedAt k init (Service.emitAt k E) (Service.update k D) a (.unary .succ i))
    (.conj (.imp (nonzeroTerm (Annotation.left z))
        (Replay.resumed k init E D scanner a i table log labels shelf args certs f))
      (.imp (.eq (Annotation.left z) .zero)
        (.imp (Formula.conj (.eq (Service.mode z) .one) reg).neg
          (.conj (.eq (Service.mode z) (.numeral 2)) min))))

def included (opts : Proof Δ (Safe.options N s labels (note (Left.Register.selected t)) r))
    (zero : Proof Δ (.eq (Annotation.left (note (Left.Register.selected t))) .zero)) :
    Proof Δ (supported t) := by
  let z := note (Left.Register.selected t)
  let L := Safe.insertion false N s labels z r
  let R := Safe.insertion true N s labels z r
  let C := Safe.collection N s z r
  let A := Left.Register.modeAt 3 t
  let B := Left.Register.modeAt 4 t
  have noL : Proof (A.neg :: Δ) L.neg := by
    have test : Proof (L :: A.neg :: Δ) L := .logical (.premise .zero)
    exact .impIntro (.impElim (.logical (.premise (.succ .zero)))
      (.conjIntro (PRA.under _ (PRA.under _ zero)) (Service.large (j := 2) (.conjLeft test))))
  have noR : Proof (B.neg :: A.neg :: Δ) R.neg := by
    have test : Proof (R :: B.neg :: A.neg :: Δ) R := .logical (.premise .zero)
    exact .impIntro (.impElim (.logical (.premise (.succ .zero)))
      (.conjIntro (PRA.under _ (PRA.under _ (PRA.under _ zero))) (Service.large (j := 3) (.conjLeft test))))
  have col : Proof (B.neg :: A.neg :: Δ) C :=
    .impElim (PRA.under _ (.impElim (PRA.under _ opts) noL)) noR
  exact .impIntro (.impIntro (.conjIntro (PRA.under _ (PRA.under _ zero))
    (Service.large (j := 4) (.conjLeft col))))

def exitAt (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a table t : Term n) :=
  ordinaryOrService k init rest fallback scanner a (Left.Register.clock t) table (fst (papers t))
    (snd (papers t)) (snd (snd (localData t))) (fst (fst (clauses t))) (fst (snd (clauses t)))
    (fst (snd (snd (clauses t)))) (snd (snd (snd (clauses t))))

def exclude {A B C : Formula n} (h : Proof Δ (.imp A.neg (.imp B.neg C)))
    (no : Proof Δ C.neg) : Proof Δ (.imp A.neg B) := by
  have out := Proof.impElim (PRA.under A.neg h) (branchAssumption _)
  exact .impIntro (.impElim (.peirce (B := .falsum)) (.impIntro (.absurd
    (.impElim (PRA.under _ (PRA.under _ no)) (.impElim (PRA.under _ out) (branchAssumption _))))))

def classify (ok : Proof Δ (live k init rest fallback scanner a table t))
    (no : Proof Δ (supported t).neg) :
    Proof Δ (exitAt k init rest fallback scanner a table t) := by
  let Z := Formula.eq (Annotation.left (note (Left.Register.selected t))) .zero
  have h := Call.dispatch (Left.Register.enter (Proof.conjLeft ok))
  have choices := Proof.conjRight (Proof.conjRight h)
  have service := Proof.conjRight (Proof.conjRight (Proof.impElim (PRA.under Z choices) assumeEq))
  exact .conjIntro (.conjLeft h) (.conjIntro (.conjLeft (.conjRight h))
    (.impIntro (exclude service (.impIntro (.impElim (PRA.under _ (PRA.under Z no))
      (included (.logical (.premise .zero)) (PRA.under _ (show Proof (Z :: Δ) Z from assumeEq))))))))

end Queue
end Answer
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
