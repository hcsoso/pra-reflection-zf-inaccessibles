import TimeTravelZF.CertificateSessionInsertionGuard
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


namespace CollectionGuard
open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 3000000



open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PageGrowth (dataAt)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open CutFiles (files padSub)

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry renaming holds → geometryAt

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.PairStep renaming result → pairData
set_option maxHeartbeats 3000000

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.LinkCall renaming resultAt → callResult
variable {v₁ v₂ v₃ v₄ : Term n}
set_option maxHeartbeats 8000000

open Support.Check.Origin (colHole collectionKey)
open Collection (ticket matrixAt serviceFrame serviceLog diagonal answerCode)
def retained (step : Proof Δ (pairData k g v₁ v₂))
    (old : Proof Δ (roofs k (header g).budget (Generate.decode v₁).board x r q h)) :
    let dst := Generate.decode v₂
    Proof Δ (roofs k (header g).budget (Pages.Collect.firstPage k (header g).budget dst) x r q h) := by
  have eq := Proof.conjLeft (Proof.conjRight step)
  exact Cross.series _ 1 (Cross.moveBoard eq (Cross.series _ 2 old))

def remaining (step : Proof Δ (pairData k g v₁ v₂))
    (room : Proof Δ (Internal.lower (Frame.fuel
      (Pages.Collect.firstPage k (header g).budget (Generate.decode v₁))) (.numeral 2))) :
    let dst := Generate.decode v₂
    Proof Δ (Internal.lower (Frame.fuel (Pages.Collect.firstPage k (header g).budget dst)) .one) := by
  let dst := Generate.decode v₂
  let N := (header g).budget
  let src := Generate.decode v₁
  let p := Series.logAt k N src.log (debit src.board) .zero 1
  let b := Pages.Collect.firstPage k N src
  have eq := Proof.conjLeft (Proof.conjRight step)
  have ctl := (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode eq))).eqTrans
    (controlEq (afterEq k N p b .one .zero .one (.binary (Machine.upperEdges k) b .zero)))
  have capacity := replaceBound (mapOne .leftCode ctl).symmEq (.refl _) room
  have final := Frame.pastControls (Δ := Δ) k N dst.log dst.board .zero .one
    (.binary (Machine.upperEdges k) (debit dst.board) .zero)
  exact replaceBound (leftField final).symmEq (.refl _) (prevAllowance capacity)

def reserveAt (c₀ a : Term n)
    (step : Proof Δ (matchesRow (Generate.decode v₁)
      (History.Insertion.issue k (header (Launch.root k c₀ a)) (Generate.decode v₀) (CollectRequest.anchorAt (Launch.root k c₀ a) (pt w (firstArg x))))))
    (pair₀ : Proof Δ (pairData k (Launch.root k c₀ a) v₁ v₂))
    (env : Proof Δ (Env.live (width k (Generate.decode v₀).board) (Env.obj w)))
    (entry : Proof Δ (Ordinary.entry (Generate.decode v₀).board (Travel.Funding.depth x)))
    (cap : Proof Δ (SetKeys.firstBound k v₀ w x)) :
    Proof Δ (Cross.saved k (header (Launch.root k c₀ a)).budget
      (Pages.Collect.firstPage k (header (Launch.root k c₀ a)).budget (Generate.decode v₂))
      (serviceFrame k (Generate.decode v₀) w x)) := by
  let src := Generate.decode v₀
  let v := Ordinary.bump 2 (width k src.board)
  let j := firstArg x
  let c := matrixAt x
  let h := Ordinary.bump 2 (size src.log)
  have hx : Proof Δ (inBoard k src.board (pt w j)) := Env.everyIndex env _
  have hi := replaceBound (.refl _) (Frame.debitLevel hx).symmEq cap
  have top := topAnchor (Launch.readRoot (Δ := Δ) k c₀ a).height
    (Batch.chargedLive hx) hi
  have data := Cross.birth step (Batch.chargedLive hx) hi (.conjRight top)
  have stored := retained pair₀ data
  have fuel := remaining pair₀ (Pages.Collect.room step entry)
  have er := Support.Check.savedRep (Δ := Δ) w v (tagTerm 5 (pair j c)) h
  have ek := savedKey (Δ := Δ) w v (tagTerm 5 (pair j c)) h
  have eh := (mapOne .pred ek).eqTrans (predSucc (.unary .succ (size src.log)))
  have ew := mapOne .succ (Frame.debitWidth (Δ := Δ) k src.board)
  have ep := (mapOne .pred er).eqTrans (predSucc (.unary .succ (width k src.board)))
  exact .conjIntro (er.eqTrans (mapOne .succ ep.symmEq)) (.conjIntro fuel
    (Cross.adjust (Support.Check.savedChoice w v h j c) (ep.eqTrans ew.symmEq)
      (er.eqTrans (mapOne .succ ew.symmEq)) eh stored))


end CollectionGuard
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