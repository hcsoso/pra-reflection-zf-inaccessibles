import TimeTravelZF.BoundarySupplyCoverGrow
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

def cell {col : Column}
    (hit : Proof Δ (Travel.slot book i (datum j f x t r w m u l A B c C D)))
    (eq : Proof Δ (.eq (field col (Env.get book i)) y)) :
    Proof Δ (Inputs.row (test col) (pair book j) (neg f) y i) := by
  have e := Inputs.value hit
  have left := Annotation.head (Annotation.head e)
  apply encode
  apply Proof.impIntro
  apply PRA.under
  exact .conjIntro (hit.eqTrans (mapOne .succ e.symmEq))
    (.conjIntro (Annotation.head left) (.conjIntro
      ((Annotation.head (Annotation.tail left)).eqTrans (tailEq _ _).symmEq) eq))

def insert (all : Proof Δ (covers book j ctx deps ann kids slots))
    (hit : Proof Δ (Travel.slot book i (datum j f x t r w m u l A B c C D))) :
    Proof Δ (covers book j (TreeScan.push (neg f) ctx) (TreeScan.push x deps)
      (TreeScan.push t ann) (TreeScan.push r kids) (TreeScan.push i slots)) := by
  have left := Annotation.head (Inputs.value hit)
  have data := Annotation.head (Annotation.tail left)
  exact .conjIntro (Inputs.extend (.conjLeft all) (cell hit
    (Annotation.tail (Annotation.tail (Annotation.head left)))))
    (.conjIntro (Inputs.extend (.conjLeft (.conjRight all)) (cell hit (Annotation.head data)))
      (Inputs.extend (.conjRight (.conjRight all)) (cell hit (Annotation.tail data))))

def add (f x t r w m u l A B c C D : Term n)
    (all : Proof Δ (covers book j ctx deps ann kids slots)) :
    let z := datum j f x t r w m u l A B c C D
    Proof Δ (covers (Travel.snoc book z) j (TreeScan.push (neg f) ctx) (TreeScan.push x deps)
      (TreeScan.push t ann) (TreeScan.push r kids) (TreeScan.push (size book) slots)) :=
  insert (grow _ all) (Travel.Birth.last _ _)

def positive (x t r a : Term n) (ne : Proof Δ (Formula.eq (hd f) (.numeral 8)).neg)
    (all : Proof Δ (covers book j ctx deps ann kids slots)) :
    Proof Δ (covers book j (TreeScan.push f ctx) (TreeScan.push x deps)
      (TreeScan.push t ann) (TreeScan.push r kids) (TreeScan.push a slots)) := by
  have skip (col : Column) (y : Term n) : Proof Δ (Inputs.row (test col) (pair book j) f y a) :=
    encode (.impIntro (.absurd (.impElim (PRA.under _ ne) assumeEq)))
  exact .conjIntro (Inputs.extend (.conjLeft all) (skip _ _))
    (.conjIntro (Inputs.extend (.conjLeft (.conjRight all)) (skip _ _))
      (Inputs.extend (.conjRight (.conjRight all)) (skip _ _)))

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
