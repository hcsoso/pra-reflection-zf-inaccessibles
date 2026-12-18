import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplayService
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

namespace Replay
namespace Call
open Collection.Service
variable {other alternate fallback : Program 3} {args vals certs origin : Term n}

open Ledger.Minimum.Gate (catalog)

def deferred (k : Nat) (init : Program 1) (other rest alternate fallback : Program 3)
    (a i labels args certs f : Term n) :=
  let g := SourceBudget.input k a
  let E := Service.emitAt k (requestAt k other rest)
  let D := Service.update k (responseAt k alternate fallback)
  let dst := Batch.Mixed.now k (Block.policyAt k init E D) g (.unary .succ i)
  let z := selectedKey args certs f
  Safe.options (header g).budget (snapshot k dst.log dst.board) labels (note z) (refAt (fst z))

def special (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels shelf args certs f origin : Term n) :=
  let E := requestAt k other rest
  let D := responseAt k alternate fallback
  let t := note (selectedKey args certs f)
  let reg := regularResult k init other rest alternate fallback scanner a i table log labels shelf args certs f origin
  let num := Least.finished k catalog init E D scanner a i table log labels shelf args certs f origin
  Formula.imp (Formula.conj (.eq (Service.mode t) .one) reg).neg
    (.imp (Formula.conj (.eq (Service.mode t) (.numeral 2)) num).neg
      (deferred k init other rest alternate fallback a i labels args certs f))

def service
    (h : Proof Δ (activeCall k init other rest alternate fallback scanner
      a i table log labels w shelf args vals certs f origin))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero)) :
    Proof Δ (special k init other rest alternate fallback scanner a i table log labels shelf args certs f origin) := by
  let R := Formula.conj (.eq (Service.mode (note (selectedKey args certs f))) .one)
    (regularResult k init other rest alternate fallback scanner a i table log labels shelf args certs f origin)
  let M := Formula.conj (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 2))
    (Least.finished k catalog init (requestAt k other rest) (responseAt k alternate fallback)
      scanner a i table log labels shelf args certs f origin)
  let O := deferred k init other rest alternate fallback a i labels args certs f
  let z := selectedKey args certs f
  let Q := Transfer.Dest.minimum (note z) (refAt (fst z)) catalog
  have out := Proof.conjRight h
  have ready := Proof.conjLeft (Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjRight out))) zero)
  have routes := Proof.conjLeft (Proof.conjRight (Proof.conjRight ready))
  have negMin : Proof (M.neg :: R.neg :: Δ) Q.neg := by
    have mode := Service.minimumMode catalog (t := note z) (r := refAt (fst z))
      (Γ := Q :: M.neg :: R.neg :: Δ) (.logical (.premise .zero))
    have no : Proof (Q :: M.neg :: R.neg :: Δ) M.neg := .logical (.premise (.succ .zero))
    exact .impIntro (.impElim no
      (.conjIntro mode (continueMinimum (PRA.under Q (PRA.under M.neg (PRA.under R.neg h)))
        (PRA.under Q (PRA.under M.neg (PRA.under R.neg zero))) mode)))
  have reg := Proof.impElim (PRA.under M.neg (PRA.under R.neg routes)) negMin
  refine .impIntro (.impIntro (.impElim (.peirce (B := .falsum)) (.impIntro (.absurd ?_))))
  have regular := Proof.impElim (PRA.under O.neg reg) (.logical (.premise .zero))
  have no : Proof (O.neg :: M.neg :: R.neg :: Δ) R.neg := .logical (.premise (.succ (.succ .zero)))
  exact .impElim no (.conjIntro (Service.regularMode regular)
    (continueRegular (PRA.under O.neg (PRA.under M.neg (PRA.under R.neg h)))
      (PRA.under O.neg (PRA.under M.neg (PRA.under R.neg zero))) (Service.regularMode regular)))

end Call
end Replay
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
