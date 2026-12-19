import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftQueue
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

open Collection.Service (modeCode modeEq)

def keepRecords {emit decide : Program 3}
    (old : Proof Δ (Records.ready k init (Block.tickets k emit) (Block.updatesAt decide) scanner
      a i table log shelf labels))
    (prior : Proof Δ (Book.current k init emit decide a i labels log shelf))
    (pass : Proof Δ (Inputs.passes (Batch.Mixed.check k (Block.policyAt k init emit decide))
      (.unary .succ i) (SourceBudget.input k a)))
    (cmd : Proof Δ (.eq (Batch.Mixed.action k (Block.policyAt k init emit decide) (SourceBudget.input k a) i)
      (Batch.Mixed.original x)))
    (pages : let g := SourceBudget.input k a
             let pol := Block.policyAt k init emit decide
             Proof Δ (.eq (Batch.Mixed.now k pol g (.unary .succ i)).log (Batch.Mixed.now k pol g i).log)) :
    Proof Δ (.conj (Records.ready k init (Block.tickets k emit) (Block.updatesAt decide) scanner
      a (.unary .succ i) table log shelf labels)
      (Book.current k init emit decide a (.unary .succ i) labels log shelf)) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init emit decide
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  have cur := Proof.conjLeft old
  have active := Proof.conjLeft (Batch.Mixed.reached (Proof.conjLeft cur))
  have clk := Proof.conjRight cur
  have sync := Proof.conjRight clk
  have len := (Proof.conjLeft sync).eqTrans (mapOne Lists.size pages).symmEq
  have tape := (Labels.advancePlain (Proof.conjLeft clk) cmd).eqTrans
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
  exact .conjIntro (.conjIntro (.conjIntro pass (.conjIntro tape (.conjIntro len safe))) reg) book

def renewed (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels tape shelf args certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let j := Term.unary .succ i
  let m := Term.unary .succ j
  let pol := policyAt k init (routeAt k other) rest (Queue.route k alternate) fallback
  let src := Batch.Mixed.now k pol g j
  let z := selectedKey args certs f
  let x := ProofTree.Move.proofAt (liveTree k (header g).budget args certs f)
  let c := returnedTree k (header g).budget args certs f
  let cs := proofs k src z x c
  Formula.conj (Call.activeCall k init (routeAt k other) rest (Queue.route k alternate) fallback scanner
    a m table log labels (positiveEnv x) shelf (formulas z) (arguments k src z x c) cs (matrixAt z) origin)
    (Bind.before k pol a m table log labels tape (formulas z) cs (matrixAt z))

def renew
    (call : Proof Δ (Call.activeCall k init (routeAt k other) rest (Queue.route k alternate) fallback scanner
      a i table log labels w shelf args vals certs f origin))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (test : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 3)))
    (history : Proof Δ (Bind.before k (policyAt k init (routeAt k other) rest (Queue.route k alternate) fallback)
      a i table log labels tape args certs f))
    (checkedRows : Proof Δ (ReserveCheck.current k (policyAt k init (routeAt k other) rest (Queue.route k alternate) fallback) a i w args vals certs)) :
    Proof Δ (renewed k init other rest alternate fallback scanner a i table log labels tape shelf args certs f origin) := by
  let g := SourceBudget.input k a
  let j := Term.unary .succ i
  let next := Queue.route k alternate
  let pol := policyAt k init (routeAt k other) rest next fallback
  let src := Batch.Mixed.now k pol g j
  let v := Batch.Mixed.reg k pol g j
  let z := selectedKey args certs f
  let x := ProofTree.Move.proofAt (liveTree k (header g).budget args certs f)
  let c := returnedTree k (header g).budget args certs f
  have both := Left.join call zero test history checkedRows
  have queue := Queue.install both test
  have arrival := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft both))
  have done := Proof.conjLeft (Proof.conjRight arrival)
  have eqs := Proof.conjRight (Proof.conjRight done)
  have one := Proof.conjLeft (Proof.conjRight (Proof.conjRight eqs))
  have grade := replaceBound one.symmEq (.refl _) (withinSelf .one)
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight call))
  have pending := Proof.conjLeft (Proof.impElim (Proof.conjLeft data) zero)
  have records := Proof.conjRight (Proof.conjLeft pending)
  have q := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight pending)))
  have tag := (modeEq v args certs f log shelf origin).eqTrans test
  have forward := Service.Regular.bypass (d := 1) (other := Call.minEmit k (routeAt k other))
    (alternate := Call.minReply k next)
    (rest := Service.Regular.Refill.roof (Call.Layout.ticket rest))
    (fallback := Service.Regular.Refill.decider k (Call.Layout.continuation k fallback))
    (Proof.conjLeft call) pending ((mapOne modeCode q).eqTrans tag)
  have action := Proof.conjLeft (Proof.conjRight (Proof.conjRight forward))
  have cmd := action.eqTrans (send k other j v g v log shelf origin test)
  have archive := keepRecords (emit := Service.emitAt k (Call.requestAt k (routeAt k other) rest))
    (decide := Service.update k (Call.responseAt k next fallback)) (i := j)
    (Proof.conjLeft records) (Proof.conjLeft (Proof.conjRight records))
    (Proof.conjLeft done) cmd (Proof.conjLeft eqs)
  have saved := Proof.conjLeft (Proof.conjRight (Proof.conjLeft call))
  have ins : Proof Δ (Synthesis.inputs k init (Call.requestAt k (routeAt k other) rest)
      (Call.responseAt k next fallback) a (.unary .succ j) table log labels (positiveEnv x) shelf
      (formulas z) (arguments k src z x c) (proofs k src z x c) (matrixAt z)) :=
    .conjIntro (.conjLeft (.conjRight both)) (.conjIntro saved (.conjIntro (memTail _ (memHead _ _)) (memHead _ _)))
  exact .conjIntro (.conjIntro ins (Synthesis.dispatchArmed
    (.conjIntro (.conjLeft archive) (.conjIntro (.conjRight archive) (.conjIntro grade queue))) ins (.refl _)))
    (.conjRight (.conjRight both))

def renewLaw (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels tape w shelf args vals certs f origin : Term n) :=
  let pol := policyAt k init (routeAt k other) rest (Queue.route k alternate) fallback
  Formula.imp (Call.activeCall k init (routeAt k other) rest (Queue.route k alternate) fallback scanner
      a i table log labels w shelf args vals certs f origin)
    (.imp (.eq (Annotation.left (note (selectedKey args certs f))) .zero)
      (.imp (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 3))
        (.imp (Bind.before k pol a i table log labels tape args certs f)
          (.imp (ReserveCheck.current k pol a i w args vals certs)
            (renewed k init other rest alternate fallback scanner a i table log labels tape shelf args certs f origin)))))

def renewInPRA (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (renewLaw k init other rest alternate fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  iterate 5 apply Proof.impIntro
  exact renew (n := 13) (k := k) (init := init) (other := other) (rest := rest) (alternate := alternate)
    (fallback := fallback) (table := .var 10) (log := .var 9) (labels := .var 8) (tape := .var 7)
    (a := .var 12) (i := .var 11) (args := .var 4) (certs := .var 2) (f := .var 1) (w := .var 6) (vals := .var 3) (origin := .var 0) (scanner := scanner) (shelf := .var 5)
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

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
