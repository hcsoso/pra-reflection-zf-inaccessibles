import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossArrival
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
namespace Answer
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
namespace Queue
open Left.Register (clock papers localData clauses)

def received (k : Nat) (pol : Program 3) (a i table log labels tape args certs f : Term n) :=
  let g := SourceBudget.input k a
  let N := (header g).budget
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  Formula.conj (MobilePair.Bind.after k pol a i table log labels tape args certs f)
    (.conj (Left.ReserveCheck.delivered k N args certs f dst)
      (.conj (Check.delivered k N args certs f dst)
        (.conj (Left.ReserveCheck.Tape.valid tape) (Check.Cells.valid (Check.packetGuard k) tape))))

def receive
    (old : Proof Δ (Left.Dual.valid k init other rest alternate fallback scanner
      a i table log labels tape w shelf args vals certs f origin)) :
    Proof Δ (received k (Left.policyAt k init other rest alternate fallback)
      a i table log labels tape args certs f) := by
  let g := SourceBudget.input k a
  let pol := Left.policyAt k init other rest alternate fallback
  have base := Proof.conjLeft old
  have ins := Proof.conjLeft (Proof.conjRight base)
  have data := Proof.conjRight (Proof.conjRight base)
  have history := Proof.conjLeft data
  have arrived := reachCall (Proof.conjLeft base) ins
  have link := Proof.conjLeft arrived
  have page := Proof.conjLeft (Proof.conjRight (Proof.conjRight link))
  have matched := Proof.conjRight arrived
  have ready := Proof.conjLeft ins
  have chk := Proof.conjLeft (Proof.conjRight ready)
  have hits := Proof.conjRight (Proof.conjRight ins)
  have book := Proof.conjRight (Proof.conjRight history)
  have carry := Proof.conjRight book
  refine .conjIntro (.conjIntro (.conjLeft history) (.conjIntro
    ((Proof.conjLeft (Proof.conjRight history)).eqTrans (mapOne Lists.size page.symmEq))
    (.conjIntro ?_ (.conjIntro (.conjLeft carry) ?_)))) ?_
  · exact Seal.WidthCheck.reindex (mapTwo .pairCode (.refl _)
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode page (.refl _)))) (.refl _) (.conjLeft book)
  · exact MobilePair.Bind.deliver (g := g) (policy := pol) (i := i) (.conjLeft ready)
      (.conjIntro (TreeCheck.select (.conjRight chk) (.conjRight hits)) (.conjRight carry))
      (.conjLeft hits) (.conjRight hits) link matched
  · have l := Proof.conjRight data
    have r := Proof.conjRight old
    exact .conjIntro (Left.ReserveCheck.deliver (policy := pol) (g := g) (i := i)
      (.conjLeft l) (.conjRight hits) link matched)
      (.conjIntro (Check.deliver (policy := pol) (g := g) (i := i)
        (.conjLeft r) (.conjRight hits) link matched) (.conjIntro (.conjRight l) (.conjRight r)))

def front (k : Nat) (pol : Program 3) (a table t : Term n) :=
  received k pol a (Left.Register.clock t) table (fst (papers t)) (snd (papers t))
    (fst (localData t)) (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))

def frontLaw (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) (a table t : Term n) :=
  Formula.imp (Left.Dual.state k init other rest alternate fallback scanner a table t)
    (front k (Left.policyAt k init other rest alternate fallback) a table t)

def frontInPRA (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (frontLaw k init other rest alternate fallback scanner (.var 2) (.var 1) (.var 0))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (receive (init := init) (scanner := scanner) (.logical (.premise .zero)))

end Queue
end Answer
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
