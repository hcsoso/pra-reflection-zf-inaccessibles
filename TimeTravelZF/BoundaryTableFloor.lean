import TimeTravelZF.BoundaryTableGradeReturn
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

namespace Graded

def capFloor (z j l A B C D : Term n)
    (credit : Proof Δ (Internal.lower N (.unary .succ L))) :
    Proof Δ (Internal.lower (cap (ChoiceBatch.pasteData N z j l A B N C D)) L) := by
  have cut : Proof Δ (.eq (cap (ChoiceBatch.pasteData N z j l A B N C D))
      (.unary .pred N)) :=
    mapOne .pred (paidFields _ _ _ _ (Reserve.amount l A N C))
  exact replaceBound cut.symmEq (.refl _) (prevAllowance credit)

def zeroPair (left : Proof Δ (.eq (Denials.rank a) .zero))
    (right : Proof Δ (.eq (Denials.rank b) .zero)) :
    Proof Δ (.eq (Denials.rank (joinCode 9 a b)) .zero) :=
  (Denials.pairRank _ _).eqTrans ((mapThree .ifZero
    ((mapTwo .sub right left).eqTrans (subZero _)) left right).eqTrans (zeroBranch _ _))

def rankZero (α υ : Nat) : Proof Δ (.eq (Denials.rank (formulaAt α υ)) .zero) := by
  have small : Proof Δ (Internal.lower (.numeral 7) (.numeral 2)) :=
    withinNext (withinNext (withinNext (withinNext (withinNext (withinSelf _)))))
  have key : Proof Δ (Internal.lower (.numeral 7) (.numeral 3)) :=
    withinNext (withinNext (withinNext (withinNext (withinSelf _))))
  have order (x y : Term n) : Proof Δ (.eq (Denials.rank (joinCode 2 x y)) .zero) :=
    .conjRight (Links.Signature.atom (replaceBound (.refl _) (headEq _ _).symmEq small))
  have roof : Proof Δ (.eq (Denials.rank (tagTerm 3 .zero)) .zero) :=
    .conjRight (Links.Signature.atom (replaceBound (.refl _) (headEq _ _).symmEq key))
  exact (Denials.binderRank 0 _).eqTrans ((mapOne _ (bodyCode α υ)).eqTrans
    (zeroPair (order _ _) (zeroPair roof (order _ _))))

def allowance (k α υ : Nat) (p : Term n) :
    Proof Δ (Internal.lower (header (SourceBudget.input k p)).budget
      (.unary .succ (required (neg (formulaAt α υ))))) := by
  have eq := (Denials.negRank (Δ := Δ) (formulaAt α υ)).eqTrans (mapOne .succ (rankZero α υ))
  have root := readRoot (Δ := Δ) k (.unary (SourceBudget.fuel k) p) p
  exact replaceBound root.budget.symmEq (mapOne .succ (mapOne .succ eq)).symmEq
    (incBound (incBound (incBound (fitOfGap (zeroAdd _)))))

end Graded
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
