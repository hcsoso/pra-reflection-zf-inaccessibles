import TimeTravelZF.CertificateSessionMinimumContextSupplyArchive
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
namespace RowBatch
open Unary (tracking)
open Path.Retain
open Service.Least.Drawing (moveTrack trackFree)
open Ledger.Seal


namespace Shipment
open Outer.SetBirth (fundedPages)
open Outer.SetBirth.Loaded.Permit
open Outer.SetBirth.Loaded.ArithmeticSeed renaming rows → seedRows
variable {test : Program 3}

def files (k : Nat) (test : Program 3) (N table p b labels tape log shelf : Term n) :=
  Formula.conj (VariableRows.retained k N table p b labels log shelf)
    (.conj (PageTest.holds test N p log)
      (.conj (fundedPages k labels tape N p table log) (Vault.Scan.holds k labels tape p log shelf)))

def move (hx : Proof Δ (inBoard k b x))
    (ep : Proof Δ (.eq P (pagesAt k N p (debit b) x j)))
    (eb : Proof Δ (.eq B (boardAt k N p (debit b) x j)))
    (id : Proof Δ (Identity.state k p b)) (pos : Proof Δ (Inputs.inRange p .zero))
    (f : Proof Δ (files k test N table p b labels tape log shelf))
    (rows : Proof Δ (seedRows k N table p b log labels tape w ctx xs cs)) :
    let L := Prefix.tags labels j
    let T := blanks tape j
    Proof Δ (.conj (files k test N table P B L T log shelf)
      (seedRows k N table P B log L T w ctx xs cs)) := by
  have recs := Proof.conjLeft f
  have len := Proof.conjLeft recs
  have saved := Proof.conjRight (Proof.conjRight recs)
  have store := Proof.conjLeft saved
  have book := Proof.conjRight saved
  have fresh := VariableRows.move ep (.refl _) B (VariableRows.runRows j hx id recs)
  have keep : ∀ {A : Formula n} {l z : Term n}, Proof (A :: Δ) (Travel.slot p l z) →
      Proof (A :: Δ) (Travel.slot P l z) := by
    intro A l z hit
    exact BankTrace.replaceSlot (PRA.under A ep)
      (saveSlot N j (PRA.under A (Batch.chargedLive hx)) hit)
  have pages := PageTest.grow (fun hit => keep hit) store (Proof.conjLeft (Proof.conjRight f))
  have bank := Proof.conjRight (Proof.conjRight f)
  have scan := extendScan hx ep len (Proof.conjRight id) store book (Proof.conjRight bank)
  have track : Proof Δ (tracking k N table p b log (size log) labels w ctx xs cs) :=
    .conjIntro id (.conjIntro pos (.conjIntro len
      (.conjIntro (.conjLeft rows) (.conjLeft (.conjRight rows)))))
  have funding := Proof.conjRight (Proof.conjLeft bank)
  have checks := Proof.conjRight funding
  have tail := Proof.conjRight (Proof.conjRight rows)
  have src : Proof Δ (kept k N table p b log labels tape w ctx xs cs) :=
    .conjIntro track (.conjIntro (.conjLeft funding) (.conjIntro (.conjLeft checks)
      (.conjIntro (.conjRight checks) (.conjRight tail))))
  have dst := movePages ep (moveBoard eb (carry j hx src))
  have contexts := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjLeft dst)))
  have funds := Proof.conjRight dst
  have tests := Proof.conjRight funds
  have certs := Proof.conjRight tests
  exact .conjIntro (.conjIntro fresh (.conjIntro pages (.conjIntro
    (.conjIntro (.conjLeft fresh) (.conjIntro (.conjLeft funds) (.conjIntro (.conjLeft tests)
      (.conjLeft certs)))) scan)))
    (.conjIntro (.conjLeft contexts) (.conjIntro (.conjRight contexts)
      (.conjIntro (.conjLeft tail) (.conjRight certs))))

end Shipment
end RowBatch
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
