import TimeTravelZF.BoundaryTableNestedLinkedBookCollectAttach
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
variable {fallback : Program 3}

def resumeCode (k : Nat) : Program 3 :=
  Prepare.router.apply₃ (.proj 2) regPart (Schedule.selectCode.apply₁ (Control.execute true k))

def update (k : Nat) (fallback : Program 3) :=
  Shared.update k (Cutting.decideAt k (switchAt 3 (resumeCode k) fallback))

def select (k : Nat) (i v g ctx cs f log shelf : Term n) :
    Proof Δ (.eq (.ternary (resumeCode k) i (pair v (Control.callState ctx cs f log shelf)) g)
      (.ternary Prepare.router g v (.unary Schedule.selectCode (Control.resumeState k g ctx cs f log shelf)))) := by
  let σ := Generate.triple i (pair v (Control.callState ctx cs f log shelf)) g
  exact ternaryComp Prepare.router (.proj 2) regPart _ σ (.equation (.proj 2 σ))
    (regEq i g (.refl _)) (unaryComp Schedule.selectCode (Control.execute true k) σ
      (Control.executeEq true k i v g ctx cs f log shelf))

def route (k : Nat) (fallback : Program 3) (i v g ctx cs f log shelf : Term n) :
    Proof Δ (.eq (.ternary (Block.updatesAt (update k fallback)) i (pair v (Control.callState ctx cs f log shelf)) g)
      (.ternary Prepare.router g v (.unary Schedule.selectCode (Control.resumeState k g ctx cs f log shelf)))) :=
  (Dispatch.skip (j := 2) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 2) (a := 12) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 2) (a := 13) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 2) (a := 14) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 2) (a := 15) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 2) (a := 8) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 2) (a := 5) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 2) (a := 6) (by decide) _ _ _ _ _ _).eqTrans
    ((hit 2 _ _ _ _ _ _).eqTrans (select k i v g ctx cs f log shelf)))))))))

def resumed (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels shelf ctx cs f : Term n) :=
  let g := SourceBudget.input k a
  let N := (header g).budget
  let z := selectedKey ctx cs f
  let pc := Term.unary .succ (counter (note z))
  let x := Annotation.left (note z)
  let w := Shelf.target ctx cs f
  let C := TreeScan.push (source z) (savedCtx z)
  let X := TreeScan.push (ProofTree.Move.proofAt (liveTree k N ctx cs f)) (savedXs z)
  let T := TreeScan.push (returnedTree k N ctx cs f) (savedTrees shelf z)
  let next := Term.unary Schedule.selectCode (Control.resumeState k g ctx cs f log shelf)
  live k init (emitAt k rest) (update k fallback) scanner a (.unary .succ i) table pc x log labels w shelf C X T next

def advance {next : Term n}
    (pre : Proof Δ (live k init (emitAt k rest) (update k fallback) scanner a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled clashRule scanner x ctx))
    (nz : Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey ctx cs (TreeScan.argument x)))))) :
    Proof Δ (resumed k init rest fallback scanner a i table log labels shelf ctx cs (TreeScan.argument x)) := by
  have r := Proof.conjLeft pre
  have nxt := (Proof.conjRight (Proof.conjRight (Proof.conjRight r))).eqTrans
    ((Schedule.selectEq _ _ _ _ _ _ _ _).symmEq.eqTrans (Schedule.clashCommand pc w xs log shelf en nz))
  have q := (Proof.conjRight (Proof.conjRight (Proof.conjRight pre))).eqTrans
    ((mapThree Prepare.router (.refl _) (.refl _) nxt).eqTrans
      (Prepare.untouched (j := 2) (by decide) _ _ _))
  have out := (Proof.conjRight (Controller.output q)).eqTrans
    (route k fallback _ _ _ ctx cs (TreeScan.argument x) log shelf)
  have done := attach pre en nz
  have site := Proof.conjRight done
  have data := Proof.conjRight site
  have tail := Proof.conjRight data
  exact .conjIntro (.conjIntro (.conjLeft done) (.conjIntro (.conjLeft site)
    (.conjIntro (.conjLeft data) (Schedule.selectEq _ _ _ _ _ _ _ _))))
    (.conjIntro (.conjLeft tail) (.conjIntro (.conjRight tail) out))

def advanceLaw (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  let f := TreeScan.argument x
  let z := selectedKey ctx cs f
  Formula.imp (live k init (emitAt k rest) (update k fallback) scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled clashRule scanner x ctx)
      (.imp (nonzeroTerm (Annotation.left (note z)))
        (resumed k init rest fallback scanner a i table log labels shelf ctx cs f)))

def advanceProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (advanceLaw k init rest fallback scanner a i table pc x log labels w shelf ctx xs cs next) :=
  .impIntro (.impIntro (.impIntro (advance (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

def advanceInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (advanceLaw k init rest fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact advanceProof _ _ _ _ _ _ _ _ _ _ _ _ _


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
