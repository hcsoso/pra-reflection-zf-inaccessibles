import TimeTravelZF.BoundarySupplyRoofLedger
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

def identityAt (k : Nat) (driver : Program 3) (g i : Term n) :=
  let row := here k driver g i
  Identity.state k row.log row.board

def preserveIdentity (step : Proof Δ (drawn k driver g i y j a e))
    (old : Proof Δ (identityAt k driver g i)) :
    Proof Δ (identityAt k driver g (.unary .succ i)) := by
  have next := Proof.conjRight (.conjRight (.conjRight step))
  exact Identity.rewriteState (.conjLeft next) (.conjRight next)
    (Identity.append _ _ _ _ _ (Prefix.Check.debitState old))

def image (k : Nat) (driver : Program 3) (g i : Term n) :=
  let later := here k driver g (.unary .succ i)
  snapshot k later.log later.board

def boardAfter (step : Proof Δ (drawn k driver g i y j a e))
    (old : Proof Δ (identityAt k driver g i)) :
    Proof Δ (Color.Checked.state (image k driver g i)) := by
  let later := here k driver g (.unary .succ i)
  let s := image k driver g i
  have next := Proof.conjRight (.conjRight (.conjRight step))
  have state := preserveIdentity step old
  have pages : Proof Δ (.eq (fst s) (archive k later.log)) := pairFields.left _ _
  have len := mapOne Lists.size (Proof.conjLeft next)
  have pos : Proof Δ (Inputs.inRange later.log .zero) :=
    replaceBound len.symmEq (.refl _)
      (extendBound (Grid.inside (Series.pageLast _ _)) (incBound (fitOfGap (zeroAdd _))))
  exact .conjIntro (.conjIntro
    (Projection.board pages pos (pairFields.right _ _) (.conjLeft state))
    (Projection.archived pages pos (.conjRight state)))
    (afterDiagonal _ (.conjRight next))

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
