import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCarry
import TimeTravelZF.BoundaryTableNestedLinkedBookCollectAtoms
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
variable {dst : Term n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Right
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
variable {ar : Term n}

open Lowering
open ProofTree.Move (form proofAt)
open ProofTree.Context (owner)
open Cert (header pointer details)
open ProofTree.Path (pick gap useLeft useRight)

namespace Carry
open Prefix.Check (paged)
open Ledger.Facts (pt)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

open Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected
open Depth.Ledger
open Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection

def recertify (e : Proof Δ (.eq c t)) (ok : Proof Δ (Head.guards L s t)) :
    Proof Δ (Head.guards L s c) :=
  .conjIntro ((mapTwo (paramCourse Ledger.Physical.step) e (.refl s)).eqTrans (.conjLeft ok))
    ((mapTwo (paramCourse TreeCheck.step) e (.refl (pair L s))).eqTrans (.conjRight ok))

def children (L s f i j : Term n) :=
  Formula.conj (.imp (.eq (hd f) (.numeral 9)) (.conj (Head.guards L s i) (Head.guards L s j)))
    (.conj (.imp (.eq (hd f) (.numeral 10)) (Head.guards L s i))
      (.imp (.eq (hd f) (.numeral 11)) (Head.guards L s i)))

def build (phys : Proof Δ (Ledger.Physical.atFrame s y f))
    (book : Proof Δ (Ledger.Facts.entry L s y f x))
    (kids : Proof Δ (children L s f i j)) :
    Proof Δ (Head.guards L s (TreeScan.node (Cert.header f x y z) (useLeft f i) (useRight f j))) := by
  refine .conjIntro (Ledger.Physical.make y z (.conjIntro phys ?_))
    (TreeCheck.make y z (.conjIntro book ?_))
  · refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))
    · let P := Formula.eq (hd f) (.numeral 9)
      have tag : Proof (P :: Δ) P := assumeEq
      have sub := Proof.impElim (.conjLeft (PRA.under P kids)) tag
      have eq := Path.paired tag i j
      exact .conjIntro (.conjLeft (recertify (.conjLeft eq) (.conjLeft sub)))
        (.conjLeft (recertify (.conjRight eq) (.conjRight sub)))
    · let P := Formula.eq (hd f) (.numeral 10)
      have tag : Proof (P :: Δ) P := assumeEq
      have sub := Proof.impElim (.conjLeft (.conjRight (PRA.under P kids))) tag
      exact .conjLeft (recertify (.conjLeft (Path.obj tag i j)) sub)
    · let P := Formula.eq (hd f) (.numeral 11)
      have tag : Proof (P :: Δ) P := assumeEq
      have sub := Proof.impElim (.conjRight (.conjRight (PRA.under P kids))) tag
      exact .conjLeft (recertify (.conjLeft (Path.num tag i j)) sub)
  · refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))
    · let P := Formula.eq (hd f) (.numeral 9)
      have tag : Proof (P :: Δ) P := assumeEq
      have sub := Proof.impElim (.conjLeft (PRA.under P kids)) tag
      have eq := Path.paired tag i j
      exact .conjIntro (.conjRight (recertify (.conjLeft eq) (.conjLeft sub)))
        (.conjRight (recertify (.conjRight eq) (.conjRight sub)))
    · let P := Formula.eq (hd f) (.numeral 10)
      have tag : Proof (P :: Δ) P := assumeEq
      have sub := Proof.impElim (.conjLeft (.conjRight (PRA.under P kids))) tag
      exact .conjRight (recertify (.conjLeft (Path.obj tag i j)) sub)
    · let P := Formula.eq (hd f) (.numeral 11)
      have tag : Proof (P :: Δ) P := assumeEq
      have sub := Proof.impElim (.conjRight (.conjRight (PRA.under P kids))) tag
      exact .conjRight (recertify (.conjLeft (Path.num tag i j)) sub)

def advanceTree (ih : Proof Δ (below k L N table p b log bound v (Travel.fields a d pivot h z) c))
    (old : Proof Δ (archived k N table p b log bound y f x c))
    (fit : Proof Δ (scope y f)) (ok : Proof Δ (Head.guards L (snapshot k p b) c)) :
    let q := Travel.fields a d pivot h z
    Proof Δ (Head.guards L (snapshot k p (Merge.output k v b q)) (run k v q c)) := by
  let q := Travel.fields a d pivot h z
  have left := replaceBound (Proof.conjLeft old).symmEq (.refl _) (leftSmaller _ _ _)
  have right := replaceBound (Proof.conjLeft old).symmEq (.refl _) (rightSmaller _ _ _)
  have ops := Proof.conjRight (Parametric.read old)
  have ph := Head.read old (Proof.conjLeft ok)
  have bk := Unary.readTree old (Proof.conjRight ok)
  refine recertify (compute v q old) (build (Atoms.physical v a d pivot h z fit (.conjLeft ph))
    (Atoms.facts v q _ _ _ fit (.conjLeft bk)) ?_)
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))
  · let P := Formula.eq (hd f) (.numeral 9)
    have tag : Proof (P :: Δ) P := assumeEq
    have kids := Proof.conjRight (Proof.impElim (.conjLeft (PRA.under P ops)) tag)
    have fit' := changeScope (w := y) (.refl _) (Cert.exposePair tag) (PRA.under P fit)
    have sub := Pass.underBoth fit'
    have ps := Proof.impElim (.conjLeft (.conjRight (PRA.under P ph))) tag
    have bs := Proof.impElim (.conjLeft (.conjRight (PRA.under P bk))) tag
    exact .conjIntro
      (earlier (PRA.under P ih) (PRA.under P left) (.conjLeft kids) (.conjLeft sub)
        (.conjIntro (.conjLeft ps) (.conjLeft bs)))
      (earlier (PRA.under P ih) (PRA.under P right) (.conjRight kids) (.conjRight sub)
        (.conjIntro (.conjRight ps) (.conjRight bs)))
  · let P := Formula.eq (hd f) (.numeral 10)
    have tag : Proof (P :: Δ) P := assumeEq
    have child := Proof.impElim (.conjLeft (.conjRight (PRA.under P ops))) tag
    have fit' := changeScope (w := y) (.refl _) (Cert.Vault.Dynamic.reveal (j := 9) tag) (PRA.under P fit)
    have eq := Proof.conjLeft (Env.extendEq (Δ := P :: Δ) false y (lhs x))
    have sub : Proof (P :: Δ) (scope (Env.extended false y (lhs x)) (tl f)) := by
      have maskEq := mapTwo (Lists.transform (.proj 1)) eq (Proof.refl (.one : Term n))
      exact Pass.bindings maskEq maskEq (Joint.openScope (lhs x) (lhs x) fit')
    have ps := Proof.impElim (.conjLeft (.conjRight (.conjRight (PRA.under P ph)))) tag
    have bs := Proof.impElim (.conjLeft (.conjRight (.conjRight (PRA.under P bk)))) tag
    exact earlier (PRA.under P ih) (PRA.under P left) (.conjRight (.conjRight child)) sub (.conjIntro ps bs)
  · let P := Formula.eq (hd f) (.numeral 11)
    have tag : Proof (P :: Δ) P := assumeEq
    have child := Proof.impElim (.conjRight (.conjRight (PRA.under P ops))) tag
    have fit' := changeScope (w := y) (.refl _) (Cert.Vault.Dynamic.reveal (j := 10) tag) (PRA.under P fit)
    have eq := Proof.conjLeft (Env.extendEq (Δ := P :: Δ) true y (lhs x))
    have sub : Proof (P :: Δ) (scope (Env.extended true y (lhs x)) (tl f)) := by
      have maskEq := mapTwo (Lists.transform (.proj 1)) eq (Proof.refl (.one : Term n))
      exact Pass.bindings maskEq maskEq (Pass.underNumber fit')
    have ps := Proof.impElim (.conjRight (.conjRight (.conjRight (PRA.under P ph)))) tag
    have bs := Proof.impElim (.conjRight (.conjRight (.conjRight (PRA.under P bk)))) tag
    exact earlier (PRA.under P ih) (PRA.under P left) (.conjRight child) sub (.conjIntro ps bs)

end Carry
end Right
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
