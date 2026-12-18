import TimeTravelZF.BoundaryTableNestedLinkedBookCollectServiceCall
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
variable {fallback : Program 3} {args certs vals : Term n}

def update (k : Nat) (fallback : Program 3) :=
  Returning.update k (switchAt 9 (Dispatch.nextTag 8) fallback)

def forward (k : Nat) (fallback : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (Block.updatesAt (update k fallback)) i (pair v (tagged 8 x)) g)
      (tagged 9 (pair v x))) :=
  (Dispatch.skip (j := 8) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 8) (a := 12) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 8) (a := 13) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 8) (a := 14) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 8) (a := 15) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 8) (a := 8) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 8) (a := 5) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 8) (a := 6) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 8) (a := 3) (by decide) _ _ _ _ _ _).eqTrans
    ((hit 8 _ _ _ _ _ _).eqTrans (Dispatch.nextEq 8 _ _ _ _))))))))))

def pending (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels w shelf args certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (emitAt k rest) (update k fallback)
  let j := Term.unary .succ i
  let dst := Batch.Mixed.now k pol g j
  let z := selectedKey args certs f
  let N := (header g).budget
  let s := snapshot k dst.log dst.board
  let code := pair (Batch.Mixed.reg k pol g j) (pair (Control.callState args certs f log shelf) origin)
  Formula.conj (Returning.landedAt k init (switchAt 9 (Controller.liftCommand k (Schedule.Transfer.issue k)) rest)
      (update k fallback) scanner a i table log labels w shelf f z)
    (.conj (.eq (Annotation.left (note z)) .zero)
    (.conj (Safe.routes N s labels (note z) (refAt (fst z)))
    (.conj (Returning.delivered k N table log (size log) labels args certs f dst)
      (.eq (Block.queued k init (emitAt k rest) (update k fallback) g j) (tagged 9 code)))))

def run {next origin : Term n}
    (pre : Proof Δ (live k init (emitAt k rest) (update k fallback) scanner a i table pc x log labels w shelf ctx xs cs next))
    (rows : let g := SourceBudget.input k a
            let src := Batch.Mixed.now k (Block.policyAt k init (emitAt k rest) (update k fallback)) g i
            Proof Δ (Shelf.valid k (header g).budget table src.log src.board log (size log) w args vals certs))
    (chk : let g := SourceBudget.input k a
           let src := Batch.Mixed.now k (Block.policyAt k init (emitAt k rest) (update k fallback)) g i
           Proof Δ (Tail.checks labels (snapshot k src.log src.board) args vals certs))
    (deny : Proof Δ (mem args (Exit.neg f))) (hit : Proof Δ (mem args f))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (nxt : Proof Δ (.eq next (waiting (Control.callState args certs f log shelf) origin))) :
    Proof Δ (pending k init rest fallback scanner a i table log labels w shelf args certs f origin) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (emitAt k rest) (update k fallback)
  have r := Proof.conjLeft pre
  have old := Proof.conjLeft r
  have passed := Proof.conjLeft (Proof.conjLeft old)
  have active := Proof.conjLeft (Batch.Mixed.reached passed)
  have site := Proof.conjLeft (Proof.conjRight r)
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have grade := Proof.conjLeft (Proof.conjRight (Proof.conjRight data))
  have q := (Proof.conjRight (Proof.conjRight (Proof.conjRight pre))).eqTrans
    ((mapThree Prepare.router (.refl _) (.refl _) nxt).eqTrans
      (Prepare.untouched (j := 8) (by decide) _ _ _))
  have done := land q passed active grade rows deny
  have landed := Returning.fromLinked (Proof.conjLeft (commands q)) done old
    (Proof.conjLeft (Proof.conjRight pre)) rows deny
  have pack := Proof.conjRight (Proof.conjRight (Proof.conjRight landed))
  have caller := Proof.conjLeft pack
  have route := Proof.impElim (Proof.conjRight (Proof.conjRight (Proof.conjRight caller))) zero
  have matchAtDst := Proof.conjLeft (Proof.conjRight pack)
  have returned := Returning.deliver (g := g) (policy := pol) (i := i) rows chk deny hit done matchAtDst
  have queue := (Proof.conjRight (Controller.output q)).eqTrans (forward k fallback _ _ _ _)
  exact .conjIntro landed (.conjIntro zero (.conjIntro route (.conjIntro returned queue)))

def clash {next : Term n}
    (pre : Proof Δ (live k init (emitAt k rest) (update k fallback) scanner a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled clashRule scanner x ctx))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey ctx cs (TreeScan.argument x)))) .zero)) :
    Proof Δ (pending k init rest fallback scanner a i table log labels w shelf ctx cs (TreeScan.argument x)
      (Decode.branch pc x w ctx xs cs log shelf)) := by
  have r := Proof.conjLeft pre
  have nxt := (Proof.conjRight (Proof.conjRight (Proof.conjRight r))).eqTrans
    ((Schedule.selectEq _ _ _ _ _ _ _ _).symmEq.eqTrans (Schedule.serviceCommand pc w xs log shelf en zero))
  have hits := Proof.conjRight (clashElim en)
  exact run pre (.conjLeft (.conjRight (.conjRight r))) (.conjLeft (.conjRight (.conjRight pre)))
    (Links.memberBridge (.conjRight hits)) (Links.memberBridge (.conjLeft hits)) zero nxt

def clashLaw (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  let f := TreeScan.argument x
  let z := selectedKey ctx cs f
  Formula.imp (live k init (emitAt k rest) (update k fallback) scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled clashRule scanner x ctx)
      (.imp (.eq (Annotation.left (note z)) .zero)
        (pending k init rest fallback scanner a i table log labels w shelf ctx cs f (Decode.branch pc x w ctx xs cs log shelf))))

def clashProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (clashLaw k init rest fallback scanner a i table pc x log labels w shelf ctx xs cs next) :=
  .impIntro (.impIntro (.impIntro (clash (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

def clashInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (clashLaw k init rest fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact clashProof _ _ _ _ _ _ _ _ _ _ _ _ _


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
