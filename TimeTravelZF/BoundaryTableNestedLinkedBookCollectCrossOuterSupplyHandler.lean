import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSupplySite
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
namespace SupplyRow
open Ledger
open Path.Retain
open Forward (issuing tickets respond)
open Theory.Compile.TowerReplay (rules)

namespace Op
variable {op : Op} {o m : Nat}
def beginCall (ok : op.tree.check o m Γ = true)
    (old : Proof Δ (Replay.active k init (issuing k (tickets (chain k rest))) (respond k fallback)
      scanner a i table pc x log labels w shelf ctx xs cs))
    (safe : Proof Δ (Branch.guards k (Block.policyAt k init (issuing k (tickets (chain k rest)))
      (respond k fallback)) a i table log labels tape w shelf ctx xs cs))
    (hit : Proof Δ (op.test Γ x ctx))
    (route : ∀ (i v g reg : Term n), Proof Δ (.eq
      (.ternary fallback (pair i reg) (pair v (Decode.branch pc x w ctx xs cs log shelf)) g)
      (op.request k reg pc x w ctx xs cs log shelf))) :
    Proof Δ (strong k init (tickets (chain k rest)) fallback scanner a table
      (op.start k (register k init rest fallback a i) i tape pc x log labels w shelf ctx xs cs)) := by
  have out := send hit old
  have need := premises ok (Proof.conjRight hit).symmEq
  have ready := Replay.recover old
  have pre := Proof.conjLeft ready
  have r := Proof.conjLeft pre
  have cur := Proof.conjLeft (Proof.conjLeft r)
  have deep := Proof.conjRight ready
  have source : Proof Δ (Synthesis.ready k (header (SourceBudget.input k a)).budget table
      (Generate.decode (register k init rest fallback a i)).log
      (Generate.decode (register k init rest fallback a i)).board log (size log) w ctx xs cs labels) :=
    .conjIntro (.conjLeft (.conjRight (.conjRight r))) (.conjIntro
      (.conjLeft (.conjRight (.conjRight pre))) (.conjRight deep))
  have bank := DownLeaf.bankAt source (.conjLeft need)
  have site := Proof.conjLeft (Proof.conjRight r)
  have frame := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have level := Proof.conjLeft (Proof.conjRight (Proof.conjRight frame))
  have fuel := Ordinary.live (.conjLeft (.conjRight site))
  have pulse := RowBatch.play old safe bank fuel (.conjLeft out)
  have done := Proof.conjLeft pulse
  have move := Proof.conjLeft (Proof.conjRight done)
  have grade := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (move))))))))))
  have saved := Proof.conjRight pulse
  have cmd := (Proof.conjRight out).eqTrans (route _ _ _ _)
  have guard := Proof.conjLeft (Proof.conjRight (Proof.conjRight saved))
  have rows := Proof.conjRight (Proof.conjRight (Proof.conjRight saved))
  have checked := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight
    (Proof.conjRight (Proof.conjRight (Proof.conjRight guard))))))
  have mark := BankTrace.target (Proof.conjLeft (Proof.conjRight cur)) bank
  have triple := BankTrace.Span.unpack (BankTrace.Span.supportAt (.conjLeft cur) mark)
  have pageEq := page k (Proof.conjLeft move) (.conjLeft (.conjRight move))
  have body := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight done)))
  have issued := land (w := w) (a := .numeral op.slot) (e := val (num op.indexTerm))
    triple.hx pageEq (.refl _) body
  have ins := deliver (.conjIntro (.conjLeft rows) (.conjIntro (.conjRight rows) (.conjRight deep)))
    checked issued
  exact ApplyNumber.launch (other := Driver.dispatch k) (rest := Driver.tailAt k (tickets (chain k rest)))
    (alternate := Driver.response k) (fallback := decision k fallback)
    (.conjIntro (.conjLeft saved) (.conjIntro (.conjLeft (.conjRight saved))
      (.conjIntro (replaceBound grade.symmEq (.refl _) level) cmd))) guard
    (.conjIntro (.conjLeft ins) (.conjIntro (.conjLeft deep) (.conjIntro (memTail _ (.conjRight need)) (memHead _ _))))
    (.conjRight ins)



def handler (k : Nat) (init : Program 1) (rest scanner : Program 3)
    (ok : op.tree.check o m Γ = true) :
    Menu.Entry k init (chain k rest) scanner where
  key := op.siteKey Γ
  reply := op.replyCode k
  shadow := op.program k init rest
  correct := by
    intro m₀ Ξ fallback a table j u old no hit route
    have data := (detect op Γ (Read.subject u) (Read.context u)).take
      ((Menu.gateEq _ _).symmEq.eqTrans hit)
    have sent : Proof Ξ (strong k init (tickets (chain k rest)) fallback scanner a table
        (op.beginAt k init rest fallback a u)) := by
      refine beginCall ok (.conjLeft old) (.conjRight old) data ?_
      intro i v g reg
      exact (route i v g reg).eqTrans (op.replyEq k i v g reg _ _ _ _ _ _ _ _)
    exact transport (op.equation k init rest fallback a j u)
      (ApplyNumber.finish sent (leftField (leftField (Proof.refl _))) no)



def recognized (ok : op.tree.check o m Γ = true)
    (site : Proof Δ (op.test Γ (Read.subject u) (Read.context u))) :
    Proof Δ (enabledAt (Menu.gate (handler k init rest scanner ok).key) u) :=
  (Menu.gateEq _ _).eqTrans ((detect op Γ _ _).give site)

end Op
end SupplyRow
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
