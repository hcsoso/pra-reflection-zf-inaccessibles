import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectReturnMember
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

namespace CounterReturn
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge chargeEdge)


open Path.Retain
open Answer.PreserveRows (denialAtAny place)
open Aux.Replay (sourceGrade)

def both (k : Nat) (N table p b log labels tape w x c P B : Term n) :=
  let v := recipient k b w (pointX x)
  let no := refutation k N p b w (pointX x) (failCert c)
  let L := snoc labels .zero
  let T := snoc tape .zero
  Formula.conj (ok k N table P B log L T v (rawAnswer 0 1 2) (positive k b w x c))
    (Loaded.valid k N table P B log L T v negative no.value no.cert)

def combine
    (funds : Proof Δ (Internal.lower (Merge.cap (travelData k N p b w)) (required negative)))
    (pages : Proof Δ (.eq P (savedPage p (debit b))))
    (boardEq : Proof Δ (.eq B (joined k N p b w)))
    (id : Proof Δ (Identity.coherent k B))
    (diag : Proof Δ (Color.Checked.state (snapshot k P B)))
    (sync : Proof Δ (Ledger.Stay.synced labels (snapshot k p b)))
    (closed : Proof Δ (Ledger.Floyd.boardClosed (snapshot k p b)))
    (old : Proof Δ (reserve k N b w))
    (hit : Proof Δ (witnessAt k P B b w (pointY x)))
    (data : Proof Δ (projected k N table p b log labels tape w x c)) :
    Proof Δ (both k N table p b log labels tape w x c P B) := by
  have facts := Proof.conjRight (Proof.conjLeft data)
  have edge := Proof.conjLeft (Proof.conjLeft facts)
  have low := Proof.conjLeft (Proof.conjRight (Proof.conjRight facts))
  have trees := Proof.conjRight data
  have cmp := alignGraph p old (.conjLeft (unpackEdge edge)) (.conjLeft (unpackEdge low))
  have graph₀ := rebuildGraph pages boardEq id cmp sync (.conjLeft trees)
  exact .conjIntro (proveAnswer (c := c) diag hit graph₀)
    (copyDenial funds (alignDenial old closed edge) pages boardEq (.conjRight trees))

def paired (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels tape w shelf args certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let N := (header g).budget
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  let m := Term.unary .succ i
  let src := Batch.Mixed.now k pol g m
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 2 m)
  let v := ProofTree.Context.resume (note (selectedKey args certs f))
  let x := valueAt k N args certs f
  let c := Shelf.returnedTree k N args certs f
  Formula.conj (returned k init rest fallback scanner a i table log labels tape w shelf args certs f origin)
    (both k N table src.log src.board log labels tape v x c dst.log dst.board)

def combineAt (j : Nat)
    (h : Proof Δ (returned (j+1) init rest fallback scanner a i table log labels tape w shelf args certs f origin)) :
    Proof Δ (paired (j+1) init rest fallback scanner a i table log labels tape w shelf args certs f origin) := by
  have info := Proof.conjLeft h
  have landed := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft info))
  have link := Proof.conjLeft landed
  have matched := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight landed))))
  have tail := Proof.conjRight info
  have data := Proof.conjRight tail
  have cur := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft (Proof.conjRight data)))
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight cur))
  have reached := Proof.conjLeft (Proof.conjRight h)
  have fields := Proof.conjRight (Proof.conjRight reached)
  have pass := Proof.conjLeft link
  have ids := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached pass))
  have sync := syncSaved len (Clocked.reached pass) (Proof.conjLeft ids)
  have id := Proof.conjLeft (Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjRight reached))))
  exact .conjIntro h (combine (allowance j a _ _ _) (.conjLeft fields) (.conjLeft (.conjRight fields))
    id (Left.checked (.conjLeft reached)) sync (.conjLeft matched) (.conjLeft tail)
    (.conjLeft (.conjRight (.conjRight h))) (.conjLeft data))

def pairedInPRA (j : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (
      .imp (awaiting .counter (j+1) init (LocalPair.sendLocal (j+1) (Driver.tailAt (j+1) rest)) (LocalPair.respondLocal (j+1) fallback) scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
        (paired (j+1) init (LocalPair.sendLocal (j+1) (Driver.tailAt (j+1) rest)) (LocalPair.respondLocal (j+1) fallback) scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (combineAt j (execute (j+1) (vals := .var 3) (.logical (.premise .zero))))

end CounterReturn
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
