import TimeTravelZF.BoundarySupplyCoverRead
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

variable {col : Column}

private def Lmap (e : Proof Δ (.eq a b)) : Proof Δ (.eq (fst a) (fst b)) := mapOne .leftCode e
private def Rmap (e : Proof Δ (.eq a b)) : Proof Δ (.eq (snd a) (snd b)) := mapOne .rightCode e

def fieldMap (col : Column) (e : Proof Δ (.eq a b)) :
    Proof Δ (.eq (field col a) (field col b)) := by
  cases col with
  | payload => exact Rmap (Rmap (Lmap (Lmap e)))
  | annotation => exact Lmap (Lmap (Rmap (Lmap e)))
  | reference => exact Rmap (Lmap (Rmap (Lmap e)))

def growOne (y : Term n) (old : Proof Δ (verifies col book j f x i)) :
    Proof Δ (verifies col (Travel.snoc book y) j f x i) := by
  have slot := Travel.Birth.keep y (Proof.conjLeft old)
  have eq := Inputs.value slot
  have info := Proof.conjRight old
  have data := Proof.conjRight info
  exact .conjIntro (slot.eqTrans (mapOne .succ eq.symmEq))
    (.conjIntro ((Lmap (Lmap (Lmap eq))).eqTrans (.conjLeft info))
      (.conjIntro ((Lmap (Rmap (Lmap (Lmap eq)))).eqTrans (.conjLeft data))
        ((fieldMap col eq).eqTrans (.conjRight data))))

def growRow (y : Term n) (old : Proof Δ (Inputs.row (test col) (pair book j) f x i)) :
    Proof Δ (Inputs.row (test col) (pair (Travel.snoc book y) j) f x i) :=
  encode (.impIntro (growOne y (.impElim (PRA.under _ (decode old)) assumeEq)))

def growArray (y : Term n) (old : Proof Δ (Inputs.aligned (test col) (pair book j) ctx xs slots)) :
    Proof Δ (Inputs.aligned (test col) (pair (Travel.snoc book y) j) ctx xs slots) :=
  Inputs.build (.conjLeft old) (.conjLeft (.conjRight old))
    (.impIntro (growRow y (Inputs.atRow (PRA.under _ old) assumeEq)))

def grow (y : Term n) (all : Proof Δ (covers book j ctx deps ann kids slots)) :
    Proof Δ (covers (Travel.snoc book y) j ctx deps ann kids slots) :=
  .conjIntro (growArray y (.conjLeft all)) (.conjIntro
    (growArray y (.conjLeft (.conjRight all))) (growArray y (.conjRight (.conjRight all))))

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
