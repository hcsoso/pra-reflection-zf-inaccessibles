import TimeTravelZF.BoundarySupplyRoofPaste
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

def carryLink (step : Proof Δ (drawn k driver g i y j a e))
    (link : Proof Δ (registration k driver g i (Physical.note receiver) u l A B c C D)) :
    Proof Δ (registration k driver g (.unary .succ i) (Physical.note receiver) u l A B c C D) := by
  have next := Proof.conjRight (.conjRight (.conjRight step))
  have moved := (ChoiceBatch.unpack link).pay.add .zero j a e
  exact (moved.change (.conjLeft next) (.conjRight next)).give

def fly (step : Proof Δ (drawn k driver g i y j a e))
    (caller : Proof Δ (receiverAt k α υ driver g i q log w x receiver))
    (link : Proof Δ (registration k driver g (.unary .succ i) (Physical.note receiver) u l A B c C D))
    (cmd : Proof Δ (.eq (inputAt k driver g (.unary .succ i))
      (OrdinaryCall.request (Physical.note receiver) (Physical.source receiver))))
    (le : Proof Δ (Internal.lower (here k driver g (.unary .succ i)).grade
      (Denials.rank (Physical.source receiver)))) :
    Proof Δ (OrdinaryCall.receipt k driver g (.unary .succ i) (Physical.note receiver)
      u l A B c C D (Physical.source receiver)) :=
  ChoiceBatch.call (.conjLeft (.conjRight step)) cmd link (Physical.funded caller link) le

def two (i : Term n) := Term.unary .succ (.unary .succ i)

def flown (k : Nat) (driver : Program 3) (g i receiver u l A B c C D : Term n) :=
  Formula.conj (Inputs.passes (checkCode k (compile k driver)) (two i) g)
    (OrdinaryCall.receipt k driver g (.unary .succ i) (Physical.note receiver)
      u l A B c C D (Physical.source receiver))

def flight (old : Proof Δ (Inputs.passes (checkCode k (compile k driver)) i g))
    (step : Proof Δ (drawn k driver g i y j a e))
    (result : Proof Δ (OrdinaryCall.receipt k driver g (.unary .succ i) (Physical.note receiver)
      u l A B c C D (Physical.source receiver))) :
    Proof Δ (flown k driver g i receiver u l A B c C D) :=
  .conjIntro ((Inputs.yes (giveGuard (.conjLeft (.conjLeft result)))).eqTrans (passes old step)) result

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
