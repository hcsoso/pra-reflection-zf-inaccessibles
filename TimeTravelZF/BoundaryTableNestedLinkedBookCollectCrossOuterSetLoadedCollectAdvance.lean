import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectShared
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

def direct (origin : Term n)
    (queue : Proof Δ (.eq x (Control.callState args certs f log shelf)))
    (nz : Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey args certs f))))) :
    Proof Δ (.eq x (Synthesis.request args certs f log shelf origin)) :=
  queue.eqTrans ((mapThree .ifZero (Proof.impElim (zeroCases _) nz)
    (Proof.refl (waiting (Control.callState args certs f log shelf) origin))
    (Proof.refl (Control.callState args certs f log shelf))).eqTrans (succBranch _ _ _)).symmEq

def advance (d₀ : Case) (j : Nat)
    (h : Proof Δ (ready (j+1) init rest fallback scanner a i table log labels tape w shelf args vals certs f origin))
    (test₀ : Proof Δ (waitingOn d₀ args certs f)) :
    Proof Δ ((successor d₀ (j+1) init rest fallback a i log labels tape shelf args certs f).valid
      (j+1) init rest fallback scanner a table origin) := by
  let k := j+1
  let tail := Driver.tailAt k rest
  let back := CounterReturn.Next.resumeAt k fallback
  have rows := Proof.conjLeft h
  have extra := Proof.conjRight h
  have pages := Proof.conjLeft extra
  have data := Proof.conjRight extra
  have neg := Proof.conjRight data
  have pos := Proof.conjRight neg
  have zero := Proof.conjLeft test₀
  have mode := Proof.conjRight test₀
  have queue := suppliedChange (Proof.conjRight pos)
    ((mapThree .ifZero zero (.refl _) (.refl _)).eqTrans (zeroBranch _ _))
  have base := Proof.conjIntro (Proof.conjLeft data)
    (Proof.conjIntro (Proof.conjLeft neg) (Proof.conjIntro (Proof.conjLeft pos)
      (Proof.conjIntro zero (Proof.conjIntro mode queue))))
  cases d₀ with
  | roof =>
    have start := GraphReply.resumeRoof (k := k) (init := init) (rest := tail) (fallback := back)
      (scanner := scanner) (a := a) (i := i) (table := table) (log := log) (labels := labels)
      (tape := tape) (w := w) (shelf := shelf) (args := args) (vals := vals) (certs := certs) (f := f)
      (origin := origin) (.conjIntro (.conjIntro (.conjIntro (.conjLeft rows) base) (.conjRight rows)) pages)
    have nz := Proof.conjRight (Proof.conjRight (Proof.conjLeft start))
    have out := Proof.conjRight start
    have saved := Proof.conjRight out
    have end₀ := Proof.conjRight saved
    exact finish (.conjLeft out) (.conjLeft saved) (.conjLeft end₀) (direct origin (.conjRight end₀) nz)
  | collection =>
    have start := GraphReply.resume j (init := init) (rest := tail) (fallback := back)
      (scanner := scanner) (a := a) (i := i) (table := table) (log := log) (labels := labels)
      (tape := tape) (w := w) (shelf := shelf) (args := args) (vals := vals) (certs := certs) (f := f)
      (origin := origin) (.conjIntro (.conjIntro (.conjIntro (.conjLeft rows) base) (.conjRight rows)) pages)
    have out := Proof.conjRight start
    have checked := Proof.conjLeft out
    have saved := Proof.conjRight checked
    have end₀ := Proof.conjRight out
    exact finish (.conjLeft checked) (.conjLeft saved) (.conjLeft end₀)
      (direct origin (.conjRight end₀) (.conjRight saved))
  | graph =>
    have pre : Proof Δ (awaiting .graph k init (emitCode k rest) (updateCode k fallback) scanner
        a i table log labels tape w shelf args vals certs f origin) :=
      .conjIntro rows (.conjIntro pages base)
    have out := Proof.conjRight (LocalPair.resume j (rest := tail) (fallback := back) pre)
    have checked := Proof.conjLeft out
    have end₀ := Proof.conjRight out
    exact finish (.conjLeft checked) (.conjRight checked) (.conjLeft end₀) (.conjRight end₀)
  | counter =>
    have pre : Proof Δ (awaiting .counter k init (emitCode k rest) (updateCode k fallback) scanner
        a i table log labels tape w shelf args vals certs f origin) :=
      .conjIntro rows (.conjIntro pages base)
    have out := Proof.conjRight (CounterReturn.resume j (rest := rest) (fallback := fallback) pre)
    have checked := Proof.conjLeft out
    have end₀ := Proof.conjRight out
    exact finish (.conjLeft checked) (.conjRight checked) (.conjLeft end₀) (.conjRight end₀)

def advanceInPRA (d₀ : Case) (j : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (
      .imp (.conj (ready (j+1) init rest fallback scanner (.var 12) (.var 11) (.var 10) (.var 9)
        (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
        (waitingOn d₀ (.var 4) (.var 2) (.var 1)))
        ((successor d₀ (j+1) init rest fallback (.var 12) (.var 11) (.var 9) (.var 8) (.var 7)
          (.var 5) (.var 4) (.var 2) (.var 1)).valid (j+1) init rest fallback scanner
          (.var 12) (.var 10) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (advance d₀ j (w := .var 6) (vals := .var 3)
    (.conjLeft (.logical (.premise .zero))) (.conjRight (.logical (.premise .zero))))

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
