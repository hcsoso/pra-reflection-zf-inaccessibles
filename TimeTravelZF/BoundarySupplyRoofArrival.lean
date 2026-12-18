import TimeTravelZF.BoundarySupplyRoofFlight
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

def arrived (k α υ : Nat) (driver : Program 3) (g i q log L receiver u : Term n) :=
  let dst := here k driver g (two i)
  let y := width k (here k driver g i).board
  let x := Term.ternary (Paste.sendAt k) (regs k driver g (.unary .succ i)) receiver (answerAt y)
  Paste.admitted (header g).budget q (snapshot k dst.log dst.board) log L (Paste.resumed receiver)
    (Physical.source receiver) x (certificate α υ (Paste.resumed receiver) (Merge.image k u y))

def arrive (q log L : Term n) (out : Proof Δ (effect k driver g i z j))
    (link : Proof Δ (registration k driver g (.unary .succ i) (Physical.note receiver) u l A B c C D))
    (trip : Proof Δ (flown k driver g i receiver u l A B c C D))
    (shape : Proof Δ (.eq (Physical.source receiver) (formulaAt α υ))) :
    Proof Δ (arrived k α υ driver g i q log L receiver u) := by
  let b := (here k driver g i).board
  let mid := here k driver g (.unary .succ i)
  let dst := here k driver g (two i)
  have result := Proof.conjLeft (.conjRight trip)
  have land := Proof.conjRight (.conjRight (.conjRight (.conjRight (.conjRight result))))
  have len := Proof.conjLeft (.conjRight (.conjRight out))
  have bound : Proof Δ (inBoard k mid.board (width k b)) :=
    replaceBound len.symmEq (.refl _) (withinSelf _)
  exact restoreRoof α υ (header g).budget dst.log mid.log q log L (Paste.resumed receiver)
    land bound (freshFlag out) shape (transmit b link)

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
