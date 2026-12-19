import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterRegCode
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
namespace Vault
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
open Annotation (consEq)
open Store (frameOf)
open Reindex
namespace Outer
open Answer.Queue (decision)
open Branch (atBranch)
variable {gate₀ : Program 1} {step₀ : Program 3}
namespace Numeric
open Source.Quote (form)
open Cert.Vault.Correspondence (agreement)
open Library.Partial (Walk.code)
open Path.Retain (TagReturn.Guard)
open ProofTree.Context (owner equalEnv)
variable {A₀ : Aux.F} {σ₀ : Nat → Aux.Num}
namespace RegularLeaf
open Ledger
open Path.Retain
open Forward (issuing tickets respond)
open Theory.Compile.TowerReplay (rules)



namespace Op
variable {op : Op} {o m : Nat}

set_option maxHeartbeats 6500000 in
def beginCall (ok : op.tree.check o m Γ = true)
    (old : Proof Δ (Replay.active k init (issuing k (tickets (chain k rest))) (respond k fallback)
      scanner a i table pc x log labels w shelf ctx xs cs))
    (safe : Proof Δ (Branch.guards k (Block.policyAt k init (issuing k (tickets (chain k rest)))
      (respond k fallback)) a i table log labels tape w shelf ctx xs cs))
    (hit : Proof Δ (op.test Γ x ctx))
    : Proof Δ (strong k init (tickets (chain k rest)) fallback scanner a table
      (op.start k (policyAt k init rest fallback) a i tape pc x log labels w shelf ctx xs cs)) := by
  let g := SourceBudget.input k a
  let pol := policyAt k init rest fallback
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  let y := Facts.pt w (.numeral op.member)
  let N := (header g).budget
  have data := Replay.recover old
  have live := Proof.conjLeft data
  have deep := Proof.conjRight data
  have facts := premises ok (Proof.conjRight hit).symmEq
  have yes := Proof.conjLeft facts
  have no := Proof.conjRight facts
  have cmd := Service.Regular.Initial.execute (other := Call.minEmit k (Driver.dispatch k))
    (alternate := Call.minReply k (Driver.response k))
    (rest := Service.Least.Drawing.Opcode.choose (Service.Least.Drawing.Route.Lookup.program Service.Least.Drawing.Route.Unified.request
      Service.Least.Drawing.Route.Unified.catalog) (Driver.tailAt k (tickets (chain k rest))))
    (fallback := Service.Least.Drawing.Opcode.choose (Service.Least.Drawing.Route.Lookup.program (Service.Least.Drawing.Route.Unified.responseAt k)
      Service.Least.Drawing.Route.Unified.catalog) (decision k fallback)) live (shape hit)
  have state := Proof.conjLeft live
  have site := Proof.conjLeft (Proof.conjRight state)
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight state))
  have checks := Proof.conjLeft (Proof.conjRight (Proof.conjRight live))
  have ready : Proof Δ (Synthesis.ready k (header g).budget table src.log src.board log
      (size log) w ctx xs cs labels) :=
    .conjIntro rows (.conjIntro checks (.conjRight deep))
  have member := Service.Regular.literal (Join.align rows yes) (.conjLeft (Synthesis.align ready yes)) (.refl _) (.refl _)
  have edge := Proof.conjLeft member
  have pin := Proof.conjLeft (Proof.conjLeft (Proof.conjRight site))
  have board := replaceBound (Prefix.Check.countEq (archive k src.log) k src.board) (.refl _) (.conjLeft edge)
  have allow : Proof Δ (Frame.mayPin k src.board y) :=
    .conjIntro board (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ pin))))
  have result := Service.Regular.advance (Proof.conjLeft state) (.conjLeft (.conjRight live)) (.conjLeft cmd) allow
  have reset := Proof.conjRight (Proof.conjRight (Proof.conjLeft result))
  have fields := Proof.conjRight (Proof.conjRight reset)
  have eq := Proof.conjLeft (Proof.conjRight fields)
  have pages := Proof.conjLeft fields

  have range := Service.Regular.Initial.rangeOfScope (Links.formulaEq (.refl _))
    (Prepare.denyScope rows no)
  have entry := Service.Regular.Initial.start op.container live deep range yes no (.conjLeft cmd)
  have prev := Proof.conjLeft entry
  have book := Proof.conjLeft (Proof.conjRight entry)
  have controls := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight entry)))
  have cand := Proof.conjLeft controls
  have draw := Service.Regular.Refill.draw prev book (.conjLeft (.conjRight cmd))
    (Service.Regular.Refill.available (.conjRight (.conjRight cand)))
  have bank := Proof.conjRight safe
  have paid := Proof.conjRight bank
  have links := Proof.conjRight paid
  have tapes := Proof.conjRight links
  have cells := Proof.conjRight (Proof.conjRight tapes)
  have checked := Proof.conjRight cells
  have neg := denial checked no
  have lit := GraphLeaf.readSeal rows checked yes
  have cur := Proof.conjLeft (Proof.conjLeft state)
  have pass := Proof.conjLeft cur
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight cur))
  have ids := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached pass))
  have sync := syncSaved len (Clocked.reached pass) (Proof.conjLeft ids)
  have next := Refill.keep (s := snapshot k src.log src.board)
    (t := snapshot k src.log (Frame.refilled N src.board y))
    (L := labels) (H := tape) (fun h => Service.Regular.Refill.keepDot N y h)
    (Service.Regular.Refill.directed k N src.log src.board y)
    (fun h => h) (fun h => h) (withinSelf _) sync (.conjLeft (.conjRight edge)) lit
  have deps := Scan.retag (Paste.viewEq k pages eq) (.refl _) (.refl _) (.refl _) (.refl _)
    (Refill.prepareRows (Inputs.pick ctx xs op.denied) neg next)
  have funds : Proof Δ (Refill.finance k labels tape N dst.log table log) :=
    .conjIntro (.conjLeft safe)
      (.conjIntro ((Proof.conjLeft bank).eqTrans (mapOne Lists.size pages.symmEq))
        (.conjIntro (MobilePair.Bank.rebase pages (.conjLeft paid)) (.conjLeft links)))
  have done := Refill.finish (A := a) (policy := pol) (i := .unary .succ i) (.conjLeft draw)
    (len.eqTrans (mapOne Lists.size pages.symmEq)) (.conjRight (.conjRight prev))
    book (Refill.relocateScan pages (.conjLeft cells)) (.conjRight controls) deps neg cand funds
  have armed := Service.Regular.Offer.prepare entry (.conjLeft (.conjRight cmd))
  have info := Proof.conjRight armed
  have cont := Proof.conjRight info
  have l := Left.ReserveCheck.Tape.blank (Left.ReserveCheck.Tape.blank (Proof.conjLeft tapes))
  have r := Check.Cells.blank (Check.Cells.blank (Proof.conjLeft (Proof.conjRight tapes)))
  exact Refill.reload (init := init) (other := Driver.dispatch k)
    (rest := Driver.tailAt k (tickets (chain k rest))) (alternate := Driver.response k)
    (fallback := decision k fallback)
    (Left.Register.direct (.conjIntro (.conjLeft armed) (.conjIntro (.conjLeft info)
      (.conjIntro (.conjLeft cont) (.conjRight (.conjRight cmd))))))
    (.conjRight cont) (.conjLeft done) (.conjLeft (.conjRight done)) (.conjRight (.conjRight done)) l r

def handler (k : Nat) (init : Program 1) (rest scanner : Program 3)
    (ok : op.tree.check o m Γ = true) :
    Menu.Entry k init (chain k rest) scanner where
  key := op.siteKey Γ
  reply :=  .zero 3
  shadow := op.program k init rest
  correct := by
    intro m₀ Ξ fallback a table j u old no hit _route
    have data := (detect op Γ (Read.subject u) (Read.context u)).take
      ((Menu.gateEq _ _).symmEq.eqTrans hit)
    have sent : Proof Ξ (strong k init (tickets (chain k rest)) fallback scanner a table
        (op.beginAt k init rest fallback a u)) := by
      exact beginCall ok (.conjLeft old) (.conjRight old) data
    exact transport (op.equation k init rest fallback a j u)
      (by
        have result := ServiceLoop.segment j sent
        have time := Proof.impElim (ServiceLoop.clockProof _ _ _ _ _ _ _ _ j) sent
        have final := Branch.unpackReturn (.conjLeft result) (.impElim (.conjRight result) no)
        have stamp : Proof Ξ (.eq (Left.Register.clock (op.beginAt k init rest fallback a u))
            (.unary .succ (.unary .succ (fst u)))) := leftField (leftField (Proof.refl _))
        exact .conjIntro final (replaceBound (pairFields.left _ _).symmEq (.refl _)
          (extendBound (withinNext (replaceBound (.refl _) stamp time))
            (withinNext (withinSelf (.unary .succ (fst u)))))))



def recognized (ok : op.tree.check o m Γ = true)
    (site : Proof Δ (op.test Γ (Read.subject u) (Read.context u))) :
    Proof Δ (enabledAt (Menu.gate (handler k init rest scanner ok).key) u) :=
  (Menu.gateEq _ _).eqTrans ((detect op Γ _ _).give site)

end Op

end RegularLeaf
end Numeric
end Outer
end Vault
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
