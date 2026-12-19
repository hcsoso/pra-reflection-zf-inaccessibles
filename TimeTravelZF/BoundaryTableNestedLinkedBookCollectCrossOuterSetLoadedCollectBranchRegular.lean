import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchSupply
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
namespace SetBirth
open Answer.Queue (decision)
open Branch (atBranch)
open Ledger
open Travel (snoc)
variable {next : Term n}

open Numeric
open Forward (tickets)
open Theory.Compile.TowerReplay (rules)

namespace Loaded
namespace Permit
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
set_option maxHeartbeats 900000
set_option pp.maxSteps 220

namespace Collect
open Ledger.Facts (pt)
open Support.Check (which)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

open TreeScan.ClosedUse (form)
open Aux.Boundary (rawQ rawAnswer graph)
variable {args vals certs origin : Term n} {fallback : Program 3}

namespace Shared
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses)

namespace Reentry
open Annotation (consEq)

namespace OrdinaryRoute
open Service.Least.Drawing
open Service.Least.Drawing.Route

namespace Table
open Numeric.Menu (gate gateEq Routes underRoute agrees)
open TreeScan.Orient (selectYes selectNo)
open Read (subject)

namespace Regular
open Ledger Path.Retain
set_option maxHeartbeats 380000
def execute
    (old : Proof Δ (branchAt k init rest fallback scanner a i table pc x log labels tape w shelf ctx xs cs))
    (cell : Proof Δ (.eq x (Travel.Funding.terminal 20 (pair j l) ctx))) :
    Proof Δ (Service.Regular.Initial.instructions k init (emitCode k rest) (updateCode k fallback)
      a i log w shelf ctx xs cs j l (Decode.branch pc x w ctx xs cs log shelf)) := by
  let other := Call.minEmit k (LocalPair.dispatchAt k (Driver.dispatch k))
  let alternate := Call.minReply k (LocalPair.routes k)
  let tail := switchAt 20 Block.roofTicket (Driver.tailAt k rest)
  let back := switchAt 20 Thin.pop (CounterReturn.Next.resumeAt k fallback)
  let g := SourceBudget.input k a
  let pol := Shared.policyAt k init rest fallback
  let u := Batch.Mixed.reg k pol g (.unary .succ i)
  have step := Controller.output (OrdinaryRoute.queued (d := 20) (by decide) (by decide) (by decide) old cell)
  have first :=  (Proof.conjLeft step).eqTrans ((Service.Regular.Initial.emit3 k other tail _ _ _ _).eqTrans
    ((Service.Regular.Initial.select Service.Regular.Initial.reset tail _ _ _ pc w xs cs log shelf cell).eqTrans
      (Service.Regular.Initial.resetEq _ _ _ pc w xs cs log shelf cell)))
  have saved := (Proof.conjRight step).eqTrans ((Service.Regular.Initial.reply3 k alternate back _ _ _ _).eqTrans
    ((Service.Regular.Initial.select Service.Regular.Initial.hold back _ _ _ pc w xs cs log shelf cell).eqTrans (Service.Regular.Initial.holdEq _ _ _ _)))
  have second := Controller.output saved
  exact .conjIntro first (.conjIntro
    ((Proof.conjLeft second).eqTrans ((Service.Regular.Initial.emit16 k other tail _ _ _ _).eqTrans (Block.roofEq _ _ _ _)))
    ((Proof.conjRight second).eqTrans ((Service.Regular.Initial.reply16 k alternate back _ _ _ _).eqTrans
      (Service.Regular.Initial.Resume.read k _ _ g u pc w xs cs log shelf cell))))



def entry (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels shelf X y d c m : Term n) :=
  let g := SourceBudget.input k a
  let emit := Service.emitAt k rest
  let decide := Service.update k fallback
  let pol := Block.policyAt k init emit decide
  let src := Batch.Mixed.now k pol g i
  let N := (header g).budget
  Formula.conj (Permit.records (Permit.combined k) k init (Block.tickets k emit) (Block.updatesAt decide) scanner
    a i table log shelf labels)
    (.conj (Book.current k init emit decide a i labels log shelf)
    (.conj (Deep.Saved.valid log shelf)
    (.conj (Internal.lower src.grade .one)
    (.conj (Regularity.candidate k N src.board y)
      (Synthesis.ready k N table src.log src.board log (size log) (Seal.Regular.frame X y)
        Seal.Regular.depsCtx (Seal.Regular.stash d m) (Service.Regular.Refill.pairTrees X y d c m) labels)))))

def pairAt (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels w shelf ctx xs cs j l : Term n) :=
  let X := Facts.pt w l
  let y := Facts.pt w j
  let no := Exit.neg (Seal.Regular.target l)
  let d := Inputs.pick ctx xs no
  let c := Join.aligned w ctx xs cs no
  let m := Inputs.pick ctx xs (joinCode 1 j l)
  entry k init rest fallback scanner a (.unary .succ i) table log labels shelf X y d c m

def start (I : Nat)
    (old : Proof Δ (branchAt k init rest fallback scanner a i table pc x log labels tape w shelf ctx xs cs))
    (range : Proof Δ (Inputs.inRange (Env.obj w) (.numeral I)))
    (yes : Proof Δ (mem ctx (joinCode 1 j (.numeral I))))
    (no : Proof Δ (mem ctx (Exit.neg (Seal.Regular.target (.numeral I)))))
    (sent : Proof Δ (Batch.Mixed.Refill.sent k (Block.policyAt k init (Service.emitAt k (emitCode k rest)) (Service.update k (updateCode k fallback)))
      (SourceBudget.input k a) i (Facts.pt w j))) :
    Proof Δ (pairAt k init (emitCode k rest) (updateCode k fallback) scanner a i table log labels w shelf ctx xs cs j (.numeral I)) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (Service.emitAt k (emitCode k rest)) (Service.update k (updateCode k fallback))
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  let y := Facts.pt w j
  let X := Facts.pt w (.numeral I)
  let den : Term n := Exit.neg (Seal.Regular.target (.numeral I))
  let d := Inputs.pick ctx xs den
  let c := Join.aligned w ctx xs cs den
  have state := Proof.conjLeft (Proof.conjLeft old)
  have site := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  have rows := Proof.conjLeft (Proof.conjRight state)
  have info := Proof.conjRight (Proof.conjRight state)
  have checks := Proof.conjLeft (Proof.conjRight info)
  have deep := Proof.conjRight (Proof.conjRight info)
  have ready : Proof Δ (Synthesis.ready k (header g).budget table src.log src.board log
      (size log) w ctx xs cs labels) :=
    .conjIntro rows (.conjIntro checks (.conjRight deep))
  have member := Service.Regular.literal (Join.align rows yes) (.conjLeft (Synthesis.align ready yes)) (.refl _) (.refl _)
  have edge := Proof.conjLeft member
  have pin := Proof.conjLeft (Proof.conjLeft (Proof.conjRight site))
  have board := replaceBound (Prefix.Check.countEq (Supply.archive k src.log) k src.board) (.refl _) (.conjLeft edge)
  have allow : Proof Δ (Frame.mayPin k src.board y) :=
    .conjIntro board (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ pin))))
  have result := Shared.Pin.advance (Proof.conjLeft state) (.conjLeft info) sent allow
  have reset := Proof.conjRight (Proof.conjRight (Proof.conjLeft result))
  have fields := Proof.conjRight (Proof.conjRight reset)
  have eq := Proof.conjLeft (Proof.conjRight fields)
  have pages := Proof.conjLeft fields
  have ctl := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight fields)))
  have more := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight ctl)))
  have gradeEq := Proof.conjLeft (Proof.conjRight more)
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have grade := replaceBound gradeEq.symmEq (.refl _) (.conjLeft (.conjRight (.conjRight data)))
  have converted := Service.Regular.Initial.convert I y range (Join.align rows no)
  have updated := Nested.change pages eq (Service.Regular.Refill.archiveAt y converted)
  have mem := Service.Regular.Refill.carry (src := src) (dst := dst) eq member
  have inputs := Service.Regular.Initial.assemble (c := c) (d := d) (a := X) (y := y) updated mem
  exact .conjIntro (.conjLeft (.conjRight result)) (.conjIntro (.conjRight (.conjRight result))
    (.conjIntro (.conjLeft deep) (.conjIntro grade (.conjIntro (Regularity.resetCandidate eq board) inputs))))


end Regular

end Table

end OrdinaryRoute

end Reentry
end Shared
end Collect
end Permit
end Loaded
end SetBirth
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
