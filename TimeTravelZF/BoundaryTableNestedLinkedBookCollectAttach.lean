import TimeTravelZF.BoundaryTableNestedLinkedBookCollectDelivery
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

namespace Returning
open Shelf (liveTree returnedTree)

def attached (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table log labels shelf ctx cs f : Term n) :=
  let g := SourceBudget.input k a
  let N := (header g).budget
  let j := Term.unary .succ i
  let pol := Block.policyAt k init (emitAt k rest) decide
  let dst := Batch.Mixed.now k pol g j
  let z := selectedKey ctx cs f
  let C := TreeScan.push (source z) (savedCtx z)
  let X := TreeScan.push (ProofTree.Move.proofAt (liveTree k N ctx cs f)) (savedXs z)
  let T := TreeScan.push (returnedTree k N ctx cs f) (savedTrees shelf z)
  Formula.conj (Records.ready k init (Block.tickets k (emitAt k rest)) (Block.updatesAt decide) scanner
      a j table log shelf labels)
    (.conj (Selected.continuation k scanner a table z dst)
    (.conj (Shelf.valid k N table dst.log dst.board log (size log) (Shelf.target ctx cs f) C X T)
    (.conj (Book.current k init (emitAt k rest) decide a j labels log shelf)
      (Tail.checks labels (snapshot k dst.log dst.board) C X T))))

def attach {next : Term n}
    (pre : Proof Δ (live k init (emitAt k rest) decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled clashRule scanner x ctx))
    (nz : Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey ctx cs (TreeScan.argument x)))))) :
    Proof Δ (attached k init rest decide scanner a i table log labels shelf ctx cs (TreeScan.argument x)) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (emitAt k rest) decide
  have pos := Links.memberBridge (Proof.conjLeft (Proof.conjRight (clashElim en)))
  have neg := Links.memberBridge (Proof.conjRight (Proof.conjRight (clashElim en)))
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft pre)))
  have checks := Proof.conjLeft (Proof.conjRight (Proof.conjRight pre))
  have step := clash pre en nz
  have run := Proof.conjLeft step
  have result := Proof.conjRight step
  have saved := Proof.conjRight result
  have lookup := Proof.conjRight saved
  have row := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft lookup)))
  have tail := Proof.conjRight lookup
  have site := Selected.ordinary (policy := pol) (g := g) (i := i)
    (Proof.conjRight (Shelf.fromContext rows neg)) run row nz
  have top := deliver (policy := pol) (g := g) (i := i) rows checks neg pos run (Proof.conjLeft tail)
  have h := Proof.conjRight tail
  have cert := Proof.conjRight top
  have base := Proof.conjRight h
  exact .conjIntro (.conjLeft result) (.conjIntro site
    (.conjIntro (Shelf.insert (.conjLeft h) (.conjLeft top))
      (.conjIntro (.conjLeft saved) (.conjIntro
        (Ledger.Physical.add (.conjLeft base) (.conjLeft cert))
        (TreeCheck.add (.conjRight base) (.conjRight cert))))))

def attachLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  let f := TreeScan.argument x
  let z := selectedKey ctx cs f
  Formula.imp (live k init (emitAt k rest) decide scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled clashRule scanner x ctx)
      (.imp (nonzeroTerm (Annotation.left (note z)))
        (attached k init rest decide scanner a i table log labels shelf ctx cs f)))

def attachProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (attachLaw k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next) :=
  .impIntro (.impIntro (.impIntro (attach (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

def attachInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (attachLaw k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact attachProof _ _ _ _ _ _ _ _ _ _ _ _ _


end Returning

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
