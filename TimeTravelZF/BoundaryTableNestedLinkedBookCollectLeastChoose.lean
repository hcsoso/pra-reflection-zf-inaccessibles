import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastSearch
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
namespace Search
variable {args certs origin next : Term n} {fallback : Program 3}

def available (args certs f : Term n) (L : List Aux.F) :=
  let z := selectedKey args certs f
  Transfer.Dest.minimum (note z) (refAt (fst z)) L

def selected (k : Nat) (A : Aux.F) (init : Program 1) (rest fallback : Program 3)
    (a i table log labels shelf args certs f origin next : Term n) :=
  Formula.conj (bodyMatches A args certs f)
    (.conj (.eq next (Output.resume k A (SourceBudget.input k a) args certs f log shelf origin))
      (restart k A init rest fallback a i table log labels shelf args certs f))

def found (k : Nat) (init : Program 1) (rest fallback : Program 3)
    (a i table log labels shelf args certs f origin next : Term n) : List Aux.F → Formula n
  | [] => .falsum
  | A :: tail => .imp (selected k A init rest fallback a i table log labels shelf args certs f origin next).neg
      (found k init rest fallback a i table log labels shelf args certs f origin next tail)

def choose (L : List Aux.F) (j u v : Term n) {Γ : List (Formula n)}
    (src : Proof Γ (Synthesis.outcome k init rest fallback scanner a i table log labels w shelf args certs f origin))
    (zero : Proof Γ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (ok : Proof Γ (available args certs f L))
    (eq : let q := Service.request u args certs f log shelf origin
          Proof Γ (.eq next (.ternary (program k L) j (pair v q) (SourceBudget.input k a)))) :
    Proof Γ (found k init rest fallback a i table log labels shelf args certs f origin next L) := by
  match L with
  | [] => exact ok
  | A :: tail =>
    let g := SourceBudget.input k a
    let q := Service.request u args certs f log shelf origin
    let σ := Generate.triple j (pair v q) g
    let P := Formula.eq (.app (check A) σ) .one
    have test := checkEq (Δ := Γ) A j v g u args certs f log shelf origin
    refine Orient.split P ?_ ?_
    · have hit : Proof (P :: Γ) P := assumeEq
      have row : Proof (P :: Γ) (bodyMatches A args certs f) := by
        rw [← subst]
        exact (Test.correct _ (free A)).take ((PRA.under P test.symmEq).eqTrans hit)
      have out := Output.read (Δ := P :: Γ) k A j v g u args certs f log shelf origin
      have cmd := (PRA.under P eq).eqTrans
        (Orient.selectYes (v := program k tail) hit out)
      have full : Proof (P :: Γ) (selected k A init rest fallback a i table log labels shelf args certs f origin next) :=
        .conjIntro row (.conjIntro cmd (recover A (PRA.under P src) (PRA.under P zero) row))
      exact .impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ full)))
    · have miss : Proof (P.neg :: Γ) P.neg := .logical (.premise .zero)
      have skip : Proof (P.neg :: Γ) (bodyMatches A args certs f).neg := by
        rw [← subst]
        exact .impIntro (.impElim (PRA.under _ miss)
          ((PRA.under _ (PRA.under P.neg test)).eqTrans
            ((Test.correct _ (free A)).give (.logical (.premise .zero)))))
      have restOK : Proof (P.neg :: Γ) (available args certs f tail) :=
        .impElim (PRA.under P.neg ok) skip
      have cmd := (PRA.under P.neg eq).eqTrans
        (Orient.selectNo (u := Output.program k A) (v := program k tail) miss (.refl _))
      exact .impIntro (PRA.under _ (choose tail j u v (PRA.under P.neg src)
        (PRA.under P.neg zero) restOK cmd))
termination_by structural L

end Search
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
