import TimeTravelZF.BoundaryTableInsertQueue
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

namespace Saved
open Track.Batch (Directed)
open Prefix.Check (project)
variable {Y Z : Term n}

namespace Dependencies
variable {book row : Term n}
open Travel (size)

variable {T : Term n}
open Track.Batch (packet)

namespace Scope
variable {ledger : Term n}
open Exit (neg)

namespace Coverage
variable {slots : Term n}
open Annotation (consEq)

namespace Directory
variable {dir orig ident : Term n}
open Links.History (item)

namespace Stage

namespace Mobile
variable {pool bound : Term n}

namespace RoofStep

variable {α υ : Nat} {child : Aux.Tree} {bs : List Bool} {env : Term n}
open Command (witnessSite higherBody)

open Positive.FirstCut (continueAt)
variable {cursorCode objectsCode : Program 3}

open Prefix.Check (paged)
open Ledger.Seal

open Regularity
open Ledger.Facts (pt)
variable {α₀ υ₀ : Nat}

open Paste.Route
open ObjectWalk (pairElim)

namespace Higher
open Aux.Boundary (higher localRoofs withHigher)

namespace Direct
open ByTable (checks)

namespace Fixed
variable {init : Program 1} {entry tail : Program 3}

def insertOutcome {k j : Nat} (hj : j ≤ k) (init : Program 1) (entry tail : Program 3)
    (p i w z y : Term n) :=
  let after := Feedback.insertPlan tail
  let driver := Feedback.screenDriver (k+1) init entry after
  let g := SourceBudget.input (k+1) p
  let v := regs (k+1) driver g i
  let t := regs (k+1) driver g (.unary .succ i)
  let b := (here (k+1) driver g .zero).board
  let mid := two i
  let dst := here (k+1) driver g (two mid)
  let path := toChild k j
  let pc := Term.binary skipLeft (bookPC k p path) (screenLeft hj)
  Formula.conj (Inputs.passes (checkCode (k+1) (compile (k+1) driver)) (two mid) g)
    (.conj (.eq (Feedback.screenQueue (k+1) init entry after g (two mid))
      (.ternary tail (pair i v) (pair t (pair (Env.extended false w y) z)) g))
    (.conj (.eq dst.grade .one)
    (.conj (available (path.length+3) b (ChoiceBatch.savedAt (k+1) driver g (.unary .succ mid) .zero))
    (.conj (available (path.length+3) b dst.board)
    (.conj (ChoiceBatch.prepared (k+1) driver g mid insertFormula (insertLeft hj) (code (leafSite hj)))
    (.conj (atCut (k+1) driver g mid (sourceTable (k+1) p) pc insertFormula (insertLeft hj) (code (leafSite hj)))
      (located (header g).budget (sourceTable (k+1) p) (leafPC hj p) dst.board (code (leafSite hj)))))))))

set_option maxHeartbeats 1200000 in
def insertStep {k j : Nat} (hj : j ≤ k)
    (screen : Proof Δ (screenOutcome hj init entry (Feedback.insertPlan tail) p i w z y)) :
    Proof Δ (insertOutcome hj init entry tail p i w z y) := by
  have ok := Proof.conjLeft screen
  have cmds := Feedback.insertCommands (Proof.conjLeft (Proof.conjRight screen))
  have tick := Proof.conjLeft cmds
  have choose := Proof.conjLeft (Proof.conjRight cmds)
  have status := Proof.conjRight (Proof.conjRight screen)
  have live := Proof.conjRight (Proof.conjRight status)
  have first := Proof.conjLeft (Proof.conjRight live)
  have funds := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight first)))
  have paid := moveFunds (insertEq hj) funds
  have outer := adjust (screenEq hj) (placed (Δ := Δ) p (atChild hj))
  have site := adjust (insertEq hj) (Placement.cut outer).right
  have ready := ChoiceBatch.prepare (Proof.conjLeft (Control.recover ok)) tick choose
    (f := insertFormula) (m := val (Source.Quote.contextP (insertContext hj)))
    (l := insertLeft hj) (r := code (leafSite hj)) (.refl _) paid
  have cost := cutCredit (Proof.conjLeft live) paid ready
  have kept := (cutGrade tick choose (Ordinary.live (Proof.conjLeft paid))).eqTrans (Proof.conjLeft status)
  have right := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight ready)))
  exact .conjIntro (ChoiceBatch.extend ok ready) (.conjIntro (.conjRight (.conjRight cmds))
    (.conjIntro kept (.conjIntro (.conjLeft cost) (.conjIntro (.conjRight cost)
      (.conjIntro ready (.conjIntro (fromPrepared site ready) (.conjIntro (leafPlaced hj p) right)))))))

def insertStepInPRA {k j : Nat} (hj : j ≤ k) (init : Program 1) (entry tail : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all
      (.imp (screenOutcome hj init entry (Feedback.insertPlan tail) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
        (insertOutcome hj init entry tail (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (insertStep hj (.logical (.premise .zero)))

end Fixed
end Direct
end Higher
end RoofStep
end Mobile
end Stage
end Directory
end Coverage
end Scope
end Dependencies
end Saved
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
