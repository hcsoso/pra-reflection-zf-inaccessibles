import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLand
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

def landedAt (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table log labels w shelf f z : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (emitAt k rest) decide
  let N := (header g).budget
  let j := Term.unary .succ i
  let dst := Batch.Mixed.now k pol g j
  Formula.conj (Selected.linked k pol g i z)
    (.conj (Records.ready k init (Block.tickets k (emitAt k rest)) (Block.updatesAt decide) scanner
      a j table log shelf labels)
    (.conj (Book.holds k labels dst.log log shelf)
    (.conj (callerAt k scanner a N table labels log shelf z dst)
    (.conj (matchAt k w f z dst)
    (.conj (contextAt k N table log shelf z dst)
      (checks labels (snapshot k dst.log dst.board) (savedCtx z) (savedXs z) (savedTrees shelf z)))))))

def fromLinked {driver : Program 3}
    (act : Proof Δ (Batch.Mixed.atCall k (Block.policyAt k init (emitAt k rest) decide) driver (SourceBudget.input k a) i))
    (done : Proof Δ (Selected.linked k (Block.policyAt k init (emitAt k rest) decide) (SourceBudget.input k a) i (selectedKey ctx cs f)))
    (old : Proof Δ (Records.ready k init (Block.tickets k (emitAt k rest)) (Block.updatesAt decide)
      scanner a i table log shelf labels))
    (prior : Proof Δ (Book.current k init (emitAt k rest) decide a i labels log shelf))
    (rows : let g := SourceBudget.input k a
            let r := Batch.Mixed.now k (Block.policyAt k init (emitAt k rest) decide) g i
            Proof Δ (Shelf.valid k (header g).budget table r.log r.board log (size log) w ctx xs cs))
    (deny : Proof Δ (mem ctx (Exit.neg f))) :
    Proof Δ (landedAt k init rest decide scanner a i table log labels w shelf f (selectedKey ctx cs f)) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (emitAt k rest) decide
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  let z := selectedKey ctx cs f
  have cur := Proof.conjLeft old
  have passed := Proof.conjLeft cur
  have active := Proof.conjLeft (Batch.Mixed.reached passed)
  have pages := Proof.conjLeft (Proof.conjRight (Proof.conjRight done))
  have clk := Proof.conjRight cur
  have sync := Proof.conjRight clk
  have len := (Proof.conjLeft sync).eqTrans (mapOne Lists.size pages).symmEq
  have tape := (Labels.advancePlain (Proof.conjLeft clk) act).eqTrans
    (Labels.fixed _ (mapOne Lists.size pages))
  have safe := Safe.relocate dst.board pages (Proof.conjRight sync)
  have store := Proof.conjRight old
  have reg : Proof Δ (Records.holds k scanner a table dst.log log shelf) :=
    .conjIntro (.conjLeft store) (Store.relocate pages (.conjRight store))
  have book : Proof Δ (Book.holds k labels dst.log log shelf) := by
    refine Book.grow ?_ (fun h => h) (.conjLeft sync) (.conjRight (.conjRight active))
      (.conjRight store) prior
    intro A j u slot
    exact (mapTwo Lists.lookup (PRA.under A pages) (.refl j)).eqTrans slot
  have neg := Shelf.fromContext rows deny
  have raw := Proof.conjRight neg
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjLeft raw)))
  have caller := Selected.lookup (z := z) (dst := dst) reg safe hit
  have tail := Proof.conjLeft (Proof.conjRight caller)
  have result := Selected.arrive raw (Proof.conjLeft neg) done hit tail
  have id := Proof.conjRight (Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached (Proof.conjLeft done))))
  have check := Tail.thawAt raw done hit tail len id (Book.lookup book (.conjLeft (.conjRight hit)))
  exact .conjIntro done (.conjIntro (.conjIntro (.conjIntro (.conjLeft done)
    (.conjIntro tape (.conjIntro len safe))) reg)
    (.conjIntro book (.conjIntro caller (.conjIntro (.conjLeft result) (.conjIntro (.conjRight result) check)))))

def rebuild (q : Proof Δ (.eq (Block.queued k init (emitAt k rest) decide (SourceBudget.input k a) i)
      (Control.callState ctx cs f log shelf)))
    (old : Proof Δ (Records.ready k init (Block.tickets k (emitAt k rest)) (Block.updatesAt decide)
      scanner a i table log shelf labels))
    (prior : Proof Δ (Book.current k init (emitAt k rest) decide a i labels log shelf))
    (grade : let pol := Block.policyAt k init (emitAt k rest) decide
             Proof Δ (Internal.lower (Batch.Mixed.now k pol (SourceBudget.input k a) i).grade .one))
    (rows : let g := SourceBudget.input k a
            let r := Batch.Mixed.now k (Block.policyAt k init (emitAt k rest) decide) g i
            Proof Δ (Shelf.valid k (header g).budget table r.log r.board log (size log) w ctx xs cs))
    (deny : Proof Δ (mem ctx (Exit.neg f))) :
    Proof Δ (landedAt k init rest decide scanner a i table log labels w shelf f (selectedKey ctx cs f)) := by
  have cur := Proof.conjLeft old
  have passed := Proof.conjLeft cur
  have active := Proof.conjLeft (Batch.Mixed.reached passed)
  have done := land q passed active grade rows deny
  exact fromLinked (Proof.conjLeft (commands q)) done old prior rows deny

def clash {next : Term n}
    (pre : Proof Δ (live k init (emitAt k rest) decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled clashRule scanner x ctx))
    (nz : Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey ctx cs (TreeScan.argument x)))))) :
    Proof Δ (landedAt k init rest decide scanner a i table log labels w shelf
      (TreeScan.argument x) (selectedKey ctx cs (TreeScan.argument x))) := by
  have r := Proof.conjLeft pre
  have site := Proof.conjLeft (Proof.conjRight r)
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have grade := Proof.conjLeft (Proof.conjRight (Proof.conjRight data))
  have nxt := (Proof.conjRight (Proof.conjRight (Proof.conjRight r))).eqTrans
    ((Schedule.selectEq _ _ _ _ _ _ _ _).symmEq.eqTrans (Schedule.clashCommand pc w xs log shelf en nz))
  have q := (Proof.conjRight (Proof.conjRight (Proof.conjRight pre))).eqTrans
    ((mapThree Prepare.router (.refl _) (.refl _) nxt).eqTrans
      (Prepare.untouched (j := 2) (by decide) _ _ _))
  exact rebuild q (.conjLeft r) (.conjLeft (.conjRight pre)) grade (.conjLeft (.conjRight (.conjRight r)))
    (Links.memberBridge (.conjRight (.conjRight (clashElim en))))

def clashLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  let f := TreeScan.argument x
  let z := selectedKey ctx cs f
  Formula.imp (live k init (emitAt k rest) decide scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled clashRule scanner x ctx)
      (.imp (nonzeroTerm (Annotation.left (note z)))
        (landedAt k init rest decide scanner a i table log labels w shelf f z)))

def clashProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (clashLaw k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next) :=
  .impIntro (.impIntro (.impIntro (clash (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

def clashInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (clashLaw k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact clashProof _ _ _ _ _ _ _ _ _ _ _ _ _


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
