import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastFire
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

namespace Service
namespace Least
namespace Routing
variable {other alternate fallback : Program 3} {args certs origin : Term n}

open Ledger.Minimum.Gate (catalog)

def matching (routes : Proof Δ (Safe.routes N s labels t r))
    (test : Proof Δ (.eq (mode t) (.numeral 2))) :
    Proof Δ (Transfer.Dest.minimum t r catalog) := by
  refine Service.dispatch routes ?_ (fun _ => .logical (.premise .zero)) ?_ ?_ ?_
  · intro h
    exact .absurd (.impElim (Anchor.distinct 2 1 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
  · intro h
    exact .absurd (.impElim (Anchor.distinct 2 3 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
  · intro h
    exact .absurd (.impElim (Anchor.distinct 2 4 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
  · intro h
    exact .absurd (.impElim (Anchor.distinct 2 5 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))

def catalogStep
    (src : Proof Δ (Synthesis.outcome k init (send k (Search.program k catalog) other rest)
      (respond k (Search.program k catalog) alternate fallback) scanner a i table log labels w shelf args certs f origin))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (test : Proof Δ (.eq (mode (note (selectedKey args certs f))) (.numeral 2))) :
    Proof Δ (finished k catalog init (send k (Search.program k catalog) other rest)
      (respond k (Search.program k catalog) alternate fallback) scanner a i table log labels shelf args certs f origin) := by
  have h := Proof.conjLeft (Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjRight src))) zero)
  have routes := Proof.conjLeft (Proof.conjRight (Proof.conjRight h))
  exact fire (other := other) (rest := rest) (alternate := alternate) (fallback := fallback) (w := w) catalog src zero test (matching (t := note (selectedKey args certs f)) (r := refAt (fst (selectedKey args certs f))) routes test)

def runLaw (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels w shelf args certs f origin : Term n) :=
  let E := send k (Search.program k catalog) other rest
  let D := respond k (Search.program k catalog) alternate fallback
  let t := note (selectedKey args certs f)
  Formula.imp (Synthesis.outcome k init E D scanner a i table log labels w shelf args certs f origin)
    (.imp (.eq (Annotation.left t) .zero)
      (.imp (.eq (mode t) (.numeral 2))
          (finished k catalog init E D scanner a i table log labels shelf args certs f origin)))

def runProof (a i table log labels w shelf args certs f origin : Term n) :
    Proof Δ (runLaw k init other rest alternate fallback scanner a i table log labels w shelf args certs f origin) :=
  .impIntro (.impIntro (.impIntro
    (catalogStep (other := other) (rest := rest) (alternate := alternate) (fallback := fallback) (w := w)
      (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero)))))

def runInPRA (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (runLaw k init other rest alternate fallback scanner (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))) := by
  repeat apply Proof.allIntro
  exact runProof _ _ _ _ _ _ _ _ _ _ _

end Routing
end Least
end Service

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
