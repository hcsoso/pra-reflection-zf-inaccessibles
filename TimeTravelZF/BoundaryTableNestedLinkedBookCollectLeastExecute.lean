import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastRoute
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
open Shelf (liveTree returnedTree)
variable {T fallback : Program 3} {next args certs origin : Term n}

def executed (k : Nat) (A : Aux.F) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels shelf args certs f origin : Term n) :=
  let N := (header (SourceBudget.input k a)).budget
  let z := selectedKey args certs f
  let x := ProofTree.Move.proofAt (liveTree k N args certs f)
  let w := Ledger.Minimum.Reply.base (Annotation.frame (note z))
  let trees := certificates A (note z) x (returnedTree k N args certs f) (savedXs z) (savedTrees shelf z)
  Formula.conj (Search.bodyMatches A args certs f)
    (.conj (restart k A init rest fallback a i table log labels shelf args certs f)
      (Synthesis.outcome k init rest fallback scanner a (.unary .succ i) table log labels w shelf
        (formulas A) trees (Ledger.Minimum.goal A) origin))

def results (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels shelf args certs f origin : Term n) : List Aux.F → Formula n
  | [] => .falsum
  | A :: tail => .imp (executed k A init rest fallback scanner a i table log labels shelf args certs f origin).neg
      (results k init rest fallback scanner a i table log labels shelf args certs f origin tail)

def finished (k : Nat) (L : List Aux.F) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels shelf args certs f origin : Term n) :=
  Formula.conj (Book.passedAt k init (emitAt k rest) (update k fallback) a (.unary .succ (.unary .succ i)))
    (results k init rest fallback scanner a i table log labels shelf args certs f origin L)

def execute (L : List Aux.F) {Γ : List (Formula n)}
    (rdy : Proof Γ (Redirected.armed k init rest fallback scanner T a (.unary .succ i) table log labels shelf next))
    (ok : Proof Γ (Search.found k init rest fallback a i table log labels shelf args certs f origin next L)) :
    Proof Γ (finished k L init rest fallback scanner a i table log labels shelf args certs f origin) := by
  match L with
  | [] => exact .absurd ok
  | A :: tail =>
    let P := Search.selected k A init rest fallback a i table log labels shelf args certs f origin next
    let Q := Search.found k init rest fallback a i table log labels shelf args certs f origin next tail
    refine casesOf (P := P) (Q := Q) ok ?_ ?_
    · have sel : Proof (P :: Γ) P := .logical (.premise .zero)
      let N := (header (SourceBudget.input k a)).budget
      let z := selectedKey args certs f
      let x := ProofTree.Move.proofAt (liveTree k N args certs f)
      let y := Ledger.Minimum.Reply.base (Annotation.frame (note z))
      let trees := certificates A (note z) x (returnedTree k N args certs f) (savedXs z) (savedTrees shelf z)
      have ins := Proof.conjRight (Proof.conjRight sel)
      have done := Synthesis.Redirected.dispatchArmed (w := y) (args := formulas A)
        (vals := replies x (savedXs z)) (certs := trees) (f := Ledger.Minimum.goal A) (origin := origin)
        (PRA.under P rdy) ins (.conjLeft (.conjRight sel))
      have active : Proof (P :: Γ) (executed k A init rest fallback scanner a i table log labels shelf args certs f origin) :=
        .conjIntro (.conjLeft sel) (.conjIntro ins done)
      exact .conjIntro (.conjLeft done)
        (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ active))))
    · have done := execute
        tail (PRA.under Q rdy) (.logical (.premise .zero))
      exact .conjIntro (.conjLeft done) (.impIntro (PRA.under _ (.conjRight done)))
termination_by structural L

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
