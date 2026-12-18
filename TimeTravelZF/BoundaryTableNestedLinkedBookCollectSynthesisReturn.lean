import TimeTravelZF.BoundaryTableNestedLinkedBookCollectSynthesisInstance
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

namespace Synthesis
open Shelf (liveTree returnedTree)
open Minimum.Reply (indexOf)
variable {args vals certs next origin : Term n}

def inputs (k : Nat) (init : Program 1) (rest fallback : Program 3)
    (a i table log labels w shelf args vals certs f : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  let src := Batch.Mixed.now k pol g i
  Formula.conj (ready k (header g).budget table src.log src.board log (size log) w args vals certs labels)
    (.conj (Deep.Saved.valid log shelf) (.conj (mem args (Exit.neg f)) (mem args f)))

def outcome (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels w shelf args certs f origin : Term n) :=
  let N := (header (SourceBudget.input k a)).budget
  let z := selectedKey args certs f
  let key := Annotation.left (note z)
  let reply := ProofTree.Move.proofAt (liveTree k N args certs f)
  let zero := Service.pending k init rest fallback scanner a i table log labels w shelf args certs f origin
  let ordinary := Returning.resumed k init (switchAt 9 (Controller.liftCommand k (Schedule.Transfer.issue k)) rest)
    (switchAt 9 (Dispatch.nextTag 8) fallback) scanner a i table log labels shelf args certs f
  Formula.conj (Book.passedAt k init (Service.emitAt k rest) (Service.update k fallback) a (.unary .succ i))
    (.conj (ArithmeticReturn.restored k N log shelf args certs f)
      (.conj (.imp (.eq key .zero) (.conj zero
        (.imp (Transfer.Dest.minimum (note z) (refAt (fst z)) Minimum.Gate.catalog)
          (Internal.lower (indexOf (Annotation.frame (note z))) (.unary .succ (lhs reply))))))
        (.imp (nonzeroTerm key) ordinary)))

def ordinary
    (pre : Proof Δ (live k init (Service.emitAt k rest) (Service.update k fallback) scanner
      a i table pc x log labels w shelf ctx xs cs next))
    (ins : Proof Δ (inputs k init rest fallback a i table log labels w shelf args vals certs f))
    (nxt : Proof Δ (.eq next (Control.callState args certs f log shelf)))
    (nz : Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey args certs f))))) :
    Proof Δ (.conj (Returning.resumed k init (switchAt 9 (Controller.liftCommand k (Schedule.Transfer.issue k)) rest)
      (switchAt 9 (Dispatch.nextTag 8) fallback) scanner a i table log labels shelf args certs f)
      (ArithmeticReturn.restored k (header (SourceBudget.input k a)).budget log shelf args certs f)) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  have ready₀ := Proof.conjLeft ins
  have rows := Proof.conjLeft ready₀
  have chk := Proof.conjLeft (Proof.conjRight ready₀)
  have old := Proof.conjIntro (Proof.conjLeft (Proof.conjRight ins)) (Proof.conjRight (Proof.conjRight ready₀))
  have neg := Proof.conjLeft (Proof.conjRight (Proof.conjRight ins))
  have pos := Proof.conjRight (Proof.conjRight (Proof.conjRight ins))
  have r := Proof.conjLeft pre
  have src := Proof.conjLeft (Proof.conjRight r)
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight src))
  have grade := Proof.conjLeft (Proof.conjRight (Proof.conjRight data))
  have q := (Proof.conjRight (Proof.conjRight (Proof.conjRight pre))).eqTrans
    ((mapThree Prepare.router (.refl _) (.refl _) nxt).eqTrans
      (Prepare.untouched (j := 2) (by decide) _ _ _))
  have out := (Proof.conjRight (Controller.output q)).eqTrans
    (Returning.route k (switchAt 9 (Dispatch.nextTag 8) fallback) _ _ _ args certs f log shelf)
  have step := Returning.rebuild q (.conjLeft r) (.conjLeft (.conjRight pre)) grade rows neg
  have run := Proof.conjLeft step
  have result := Proof.conjRight step
  have saved := Proof.conjRight result
  have lookup := Proof.conjRight saved
  have row := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft lookup)))
  have tail := Proof.conjRight lookup
  have site := Selected.ordinary (policy := pol) (g := g) (i := i)
    (Proof.conjRight (Shelf.fromContext rows neg)) run row nz
  have top := Returning.deliver (policy := pol) (g := g) (i := i) rows chk neg pos run (Proof.conjLeft tail)
  have h := Proof.conjRight tail
  have cert := Proof.conjRight top
  have base := Proof.conjRight h
  refine .conjIntro ?_ (ArithmeticReturn.deliver (policy := pol) (g := g) (i := i)
    rows old neg pos run (.conjLeft tail))
  exact .conjIntro (.conjIntro (.conjLeft result) (.conjIntro site
    (.conjIntro (Shelf.insert (.conjLeft h) (.conjLeft top)) (Schedule.selectEq _ _ _ _ _ _ _ _))))
    (.conjIntro (.conjLeft saved) (.conjIntro (.conjIntro
      (Ledger.Physical.add (.conjLeft base) (.conjLeft cert))
      (TreeCheck.add (.conjRight base) (.conjRight cert))) out))

end Synthesis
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
