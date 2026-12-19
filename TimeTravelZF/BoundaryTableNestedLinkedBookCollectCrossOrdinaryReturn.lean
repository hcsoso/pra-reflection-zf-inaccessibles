import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOrdinaryData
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
namespace Branch
open Left.Register (papers localData clauses)

def schema (k : Nat) (policy : Program 3) : Formula 12 :=
  guards k policy (.var 9) (.var 10) (.var 11) (.var 2) (.var 3) (.var 1) (.var 4) (.var 5)
    (.var 6) (.var 7) (.var 8)

theorem inst (k : Nat) (policy : Program 3) (a i table log labels tape w shelf ctx xs cs : Term n) :
    (schema k policy).subst (Replay.values .zero tape log labels w shelf ctx xs cs a i table) =
      guards k policy a i table log labels tape w shelf ctx xs cs := by
  unfold schema
  rw [subst]
  rfl

def write (eq : Proof Δ (.eq t (Replay.pack pc x log labels w shelf ctx xs cs)))
    (active : Proof Δ (Replay.active k init rest decide scanner a i table pc x log labels w shelf ctx xs cs))
    (ok : Proof Δ (guards k (Block.policyAt k init rest decide) a i table log labels tape w shelf ctx xs cs)) :
    Proof Δ (state k init rest decide scanner a i table tape t) := by
  refine .conjIntro (Replay.store eq active) ?_
  have lbl := leftField eq
  have frame := rightField (rightField (rightField eq))
  have pairIn := leftField (rightField frame)
  have certs := rightField (rightField frame)
  have pages := rightField certs
  rw [← inst] at ok ⊢
  refine Annotation.transport (A := schema k (Block.policyAt k init rest decide))
    (free _ _ _ _ _ _ _ _ _ _ _ _ _) ?_ ok
  exact consEq (.refl _) (consEq (.refl _) (consEq (leftField pages).symmEq
    (consEq lbl.symmEq (consEq (leftField frame).symmEq (consEq (rightField pages).symmEq
    (consEq (leftField pairIn).symmEq (consEq (rightField pairIn).symmEq (consEq (leftField certs).symmEq
    (fun _ => .refl _)))))))))

def ordinary
    (old : Proof Δ (Left.Dual.valid k init other rest alternate fallback scanner
      a i table log labels tape w shelf args vals certs f origin))
    (cells : Proof Δ (Vault.current k (Left.policyAt k init other rest alternate fallback)
      a i labels tape log shelf))
    (nz : Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey args certs f))))) :
    Proof Δ (state k init (Service.emitAt k (Call.requestAt k other rest))
      (Service.update k (Call.responseAt k alternate fallback)) scanner a (.unary .succ i) table tape
      (Replay.resume k a log labels shelf args certs f)) := by
  have base := Proof.conjLeft old
  have arm := Proof.conjLeft base
  have ins := Proof.conjLeft (Proof.conjRight base)
  have cmd : Proof Δ (.eq (Synthesis.request args certs f log shelf origin)
      (Control.callState args certs f log shelf)) :=
    (mapThree .ifZero (.impElim (zeroCases _) nz) (.refl _) (.refl _)).eqTrans (succBranch _ _ _)
  have back := Synthesis.ordinaryArmed arm ins cmd nz
  have recd := Answer.Queue.receive old
  have mobile := Proof.conjLeft recd
  have data := Proof.conjRight mobile
  have bank := Proof.conjRight data
  have mems := Proof.conjRight (Proof.conjRight (Proof.conjRight recd))
  have rows := restoreContext old cells
  exact write (.refl _) (Replay.enter (.conjLeft back) (.conjRight back))
    (.conjIntro (.conjLeft mobile) (.conjIntro (.conjLeft data)
      (.conjIntro (.conjLeft bank) (.conjIntro (.conjLeft (.conjRight bank))
        (.conjIntro (.conjLeft mems) (.conjIntro (.conjRight mems) rows))))))

end Branch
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
