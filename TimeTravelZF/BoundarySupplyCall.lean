import TimeTravelZF.BoundarySupplyHistory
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

namespace Paste
open Travel.Birth (boundedEdge)
open Ledger.Seal
open Prefix.Check (paged rowValue trace)
variable {ar : Term n}

namespace Route
open Travel.Agreement
open Cert.Vault.Correspondence (agreement)
open Travel.Agreement.ObjectWalk (pairElim)

variable {index : Term n}

def fromContext
    (old : Proof Δ (result k policy g i L w a (val (num term)) (Truth.value w term) z log))
    (ticket : Proof Δ (receipt k policy g i receiver u l A B c C D))
    (post : Proof Δ (done k (header g) (now k policy g (.unary .succ i))
      (now k policy g (.unary .succ (.unary .succ i)))))
    (sent : Proof Δ (handoff k policy g i L w a z log u index receiver l A B c C D term))
    (rows : let src := now k policy g i
            Proof Δ (Context.checks (header g).budget (snd (snd g))
              (snapshot k src.log src.board) log w ctx xs (TreeScan.push receiver cs)))
    (atHead : Proof Δ (Travel.slot ctx .zero (Delivery.denial a (val (num term)))))
    (shape : Proof Δ (.eq (source receiver) (Row.supply r e))) :
    Proof Δ (receivedAt k policy g i L w z log u receiver r term e (rowLevel (resumed receiver) e)) := by
  have midState := Proof.conjRight (Proof.conjLeft (Proof.conjLeft (Proof.conjRight old)))
  have row := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  have valid := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight old))))
  have drawn := Preserve.draw (header g).budget (Truth.value w term) valid rows
  have current := Preserve.transport (Proof.conjLeft row) (Proof.conjLeft (Proof.conjRight row)) drawn
  have use := headReceiver (f := Row.supply a (val (num term))) current atHead
  have link := Proof.conjLeft ticket
  have info := derive link use shape
  have coherent := Proof.conjLeft (Proof.conjLeft midState)
  have dom := domain link coherent info
  have same := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight info)))
  have hx := Proof.conjLeft (Identity.read coherent same)
  have land := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft sent))
  have out := (Regularity.landed (Proof.conjRight land)).realign dom hx same
  exact concludeAt ticket post sent shape (.conjLeft info) (.refl _) out

end Route
end Paste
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
