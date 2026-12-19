import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSupplyTicket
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



def page (k : Nat) (ep : Proof Δ (.eq P p)) (eb : Proof Δ (.eq B b)) :
    Proof Δ (.eq (snapshot k P B) (snapshot k p b)) := by
  have rest := mapOne .rightCode eb
  exact mapTwo .pairCode (mapTwo (Lists.transform (Supply.pageReader k)) ep (.refl _))
    (mapTwo .pairCode (mapTwo (Lists.transform (Prefix.Check.reader k))
      (mapOne Lists.indices (mapOne (Machine.width k) eb)) eb)
      (mapTwo .pairCode (mapOne .leftCode rest) (mapOne .rightCode (mapOne .rightCode rest))))

def bankMove (eq : Proof Δ (.eq t s)) (old : Proof Δ (Ledger.tagged labels s y Ledger.bank)) :
    Proof Δ (Ledger.tagged labels t y Ledger.bank) := by
  have pt := mapTwo getDefault (mapOne .leftCode (mapOne .rightCode eq.symmEq)) (Proof.refl y)
  exact Ledger.moveTag (.conjIntro (mapOne .leftCode pt) (mapOne .leftCode (mapOne .rightCode pt))) old

def admission (labels s w a e d j z : Term n) :=
  Formula.conj (Travel.Agreement.agrees s (plus d j) (plus d j))
    (.conj (Ledger.tagged labels s (Facts.pt w a) Ledger.bank)
    (.conj (boundedEdge s (plus d j) (Facts.pt w a))
      (TreeCheck.ok labels s (Depth.Bank.bodyTree w a e d j z))))

def token (y : Term n) := Multi.row (BankTrace.Span.below (BankTrace.Span.below y)) (BankTrace.Span.below y) y

def land (hx : Proof Δ (inBoard k b (BankTrace.Span.below (BankTrace.Span.below (Facts.pt w a)))))
    (eq : Proof Δ (.eq t (snapshot k
      (pagesAt k N p (debit b) (BankTrace.Span.below (BankTrace.Span.below (Facts.pt w a))) j)
      (boardAt k N p (debit b) (BankTrace.Span.below (BankTrace.Span.below (Facts.pt w a))) j))))
    (value : Proof Δ (.eq j (Paste.rowLevel w e)))
    (row : Proof Δ (BankTrace.Span.result k N p (debit b) labels
      (BankTrace.Span.below (BankTrace.Span.below (Facts.pt w a))) (BankTrace.Span.below (Facts.pt w a)) (Facts.pt w a) j)) :
    Proof Δ (admission (Prefix.tags labels j) t w a e (width k (debit b)) j (token (Facts.pt w a))) := by
  let y := Facts.pt w a
  let x := BankTrace.Span.below (BankTrace.Span.below y)
  let ar := Supply.archive k (pagesAt k N p (debit b) x j)
  have tail := Proof.conjRight row
  have edge := Proof.conjLeft (Proof.conjRight tail)
  have diag : Travel.Agreement.ProofTree.Depth.Diagonal Δ
      (Prefix.Check.paged ar k (boardAt k N p (debit b) x j)) :=
    Prefix.Check.diagonal ar N p j (Batch.chargedLive hx)
  have reply := Paste.makeAt .zero .zero .zero value diag (Proof.conjLeft row)
    (Proof.conjRight (Proof.conjRight tail)) (.conjLeft tail) edge
  have tree := Proof.conjLeft (Proof.conjRight reply)
  exact .conjIntro (OrdinaryCall.changeAgreement eq (diag (.conjLeft edge)))
    (.conjIntro (bankMove eq (.conjLeft tail)) (.conjIntro (Travel.Birth.moveEdge eq edge)
      ((mapTwo (paramCourse TreeCheck.step) (.refl _) (mapTwo .pairCode (.refl _) eq)).eqTrans tree)))

def deliver (state : Proof Δ (Synthesis.ready k N table p b log bound w ctx xs cs labels))
    (old : Proof Δ (Vault.checked k labels tape (snapshot k p b) w ctx xs cs))
    (h : Proof Δ (admission labels (snapshot k p b) w a e d j z)) :
    let ctx' := TreeScan.push (Depth.Row.supply a e) ctx
    let xs' := TreeScan.push (Depth.Bank.argument d j z) xs
    let cs' := TreeScan.push (Depth.Bank.bodyTree w a e d j z) cs
    Proof Δ (.conj (Synthesis.ready k N table p b log bound w ctx' xs' cs' labels)
      (Vault.checked k labels tape (snapshot k p b) w ctx' xs' cs')) := by
  have both := Proof.conjRight (Proof.conjRight h)
  exact .conjIntro (insert state (.conjLeft h) (.conjLeft both) (.conjRight both))
    (protect old (.conjLeft h) (.conjLeft (.conjRight h)))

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
