import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyCallRegister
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

namespace Register
open ReserveCheck
open Collection.Service (modeCode modeEq)

def nextLeft (k : Nat) (init : Program 1) (other rest alternate fallback : Program 3)
    (a i log labels tape shelf args certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let j := Term.unary .succ i
  let m := Term.unary .succ j
  let pol := policyAt k init (routeAt k other) rest (Queue.route k alternate) fallback
  let src := Batch.Mixed.now k pol g j
  let z := selectedKey args certs f
  let x := ProofTree.Move.proofAt (liveTree k (header g).budget args certs f)
  let c := returnedTree k (header g).budget args certs f
  let cs := proofs k src z x c
  pack m log labels tape (positiveEnv x) shelf (formulas z) (arguments k src z x c) cs (matrixAt z) origin

def nextRight (k : Nat) (init : Program 1) (other rest alternate fallback : Program 3)
    (a i log labels tape shelf args certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let j := Term.unary .succ i
  let N := (header g).budget
  let reply := Queue.route k alternate
  let pol := policyAt k init (routeAt k other) rest reply fallback
  let src := Batch.Mixed.now k pol g j
  let w := ProofTree.Context.resume (note (selectedKey args certs f))
  let x := ProofTree.Move.proofAt (liveTree k N args certs f)
  let c := returnedTree k N args certs f
  let m := pairProof k N src.log (debit src.board) (lhs x) (Facts.pt w .zero) (pair (lhs (rhs (rhs x))) (lhs (rhs (lhs c))))
  let v := Env.extended false w (lhs x)
  let pos := Depth.atom v literalCode m
  let F := bodyOf (Annotation.frame (note (selectedKey args certs f)))
  let more := pairTape k N src.log (debit src.board) tape w x c F
  pack (.unary .succ j) log (newLabels labels) more v shelf
    (Service.Least.two literalCode (Exit.neg literalCode))
    (Service.Least.two m (rhs (rhs (rhs x)))) (Service.Least.two pos (rhs (rhs (lhs c)))) literalCode origin

def advanced (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table t : Term n) :=
  Formula.conj (.eq (clock t) (.unary .succ (.unary .succ i)))
    (state k init (routeAt k other) rest (Queue.route k alternate) fallback scanner a table t)

def stamp (i log labels tape w shelf args vals certs f origin : Term n) :
    Proof Δ (.eq (clock (pack i log labels tape w shelf args vals certs f origin)) i) :=
  leftField (leftField (Proof.refl _))

def advanceLeft
    (old : Proof Δ (valid k init (routeAt k other) rest (Queue.route k alternate) fallback scanner
      a i table log labels tape w shelf args vals certs f origin))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (test : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 3))) :
    Proof Δ (advanced k init other rest alternate fallback scanner a i table
      (nextLeft k init other rest alternate fallback a i log labels tape shelf args certs f origin)) := by
  have call := enter old
  have history := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  have reserve := Proof.conjRight (Proof.conjRight (Proof.conjRight old))
  have checkedRows := Proof.conjLeft reserve
  have readyAtNext := continueLeft call zero test history reserve
  have ready := Proof.conjLeft readyAtNext
  have tail := Proof.conjRight readyAtNext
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
  refine .conjIntro (stamp _ _ _ _ _ _ _ _ _ _ _) (write (.refl _) ?_)
  exact .conjIntro (.conjIntro (.conjLeft archive) (.conjIntro (.conjRight archive) (.conjIntro grade (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ queue)))))))
    (.conjIntro (.conjLeft (.conjLeft ready)) (.conjIntro (.conjRight ready) tail))

def advanceRight
    (old : Proof Δ (valid k init (routeAt k other) rest (Queue.route k alternate) fallback scanner
      a i table log labels tape w shelf args vals certs f origin))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (test : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 4))) :
    Proof Δ (advanced k init other rest alternate fallback scanner a i table
      (nextRight k init other rest alternate fallback a i log labels tape shelf args certs f origin)) := by
  have call := enter old
  have history := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  have reserve := Proof.conjRight (Proof.conjRight (Proof.conjRight old))
  have readyAtNext := ReserveCheck.continueRight call zero test history reserve
  have ready := Proof.conjLeft readyAtNext
  have tail := Proof.conjRight readyAtNext
  have book := Bind.weaken (Bind.arrive call zero history)
  have adv := Ticket.send (other := onThree (emitTripAt k) other)
    (alternate := Queue.route k alternate) call zero test book
  have q := LaunchPair.install (other := onThree (emitTripAt k) other)
    (alternate := onThree (Queue.program k) alternate) call zero test
  have pending := Proof.conjLeft (Proof.impElim
    (Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight call)))) zero)
  have step := Proof.conjLeft (Proof.conjLeft pending)
  have one := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight step))))
  have draw := Proof.conjLeft adv
  have pairStep := Proof.conjLeft draw
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight pairStep))))
  have grade := replaceBound (eq.eqTrans one).symmEq (.refl _) (withinSelf .one)
  have archive := Proof.conjRight draw
  refine .conjIntro (stamp _ _ _ _ _ _ _ _ _ _ _) (write (.refl _) ?_)
  exact .conjIntro (.conjIntro (.conjLeft archive) (.conjIntro (.conjRight archive) (.conjIntro grade (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ q)))))))
    (.conjIntro (.conjLeft (.conjLeft ready)) (.conjIntro (.conjRight ready) tail))

end Register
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
