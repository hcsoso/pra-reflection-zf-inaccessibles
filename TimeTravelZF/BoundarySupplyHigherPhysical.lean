import TimeTravelZF.BoundarySupplyHigherOrder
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

namespace Control
variable {init : Program 1} {step rest : Program 3}

open Travel.Birth (boundedEdge)

def certify (α υ : Nat) (w y : Term n)
    (lo : Proof Δ (boundedEdge s (pt w (.numeral α)) y))
    (hi : Proof Δ (boundedEdge s y (pt w (.numeral υ)))) :
    Proof Δ (Ledger.Physical.ok s (certificate α υ w y)) := by
  have e := Proof.conjLeft (Env.extendEq (Δ := Δ) false w y)
  have head := (mapTwo getDefault e (.refl .zero)).eqTrans (Env.first _ _)
  have tail := fun (a : Nat) =>
    (mapTwo getDefault e (.refl (.numeral (a+1)))).eqTrans (Env.next _ _ (.numeral a))
  have upper := Paste.reindex head.symmEq (tail υ).symmEq hi
  have lower := Paste.reindex (tail α).symmEq head.symmEq lo
  exact Ledger.Physical.object (Ledger.Physical.combine
    (Ledger.Physical.leaf (by decide) (Ledger.Physical.order upper))
    (Ledger.Physical.combine
      (Ledger.Physical.leaf (by decide) (Ledger.Physical.other (by decide) (by decide) (by decide)))
      (Ledger.Physical.leaf (by decide) (Ledger.Physical.order lower))))

def outputTree (k α υ : Nat) (driver : Program 3) (g i receiver u : Term n) :=
  let dst := here k driver g (two i)
  let y := Merge.image k u (width k (here k driver g i).board)
  Ledger.Physical.ok (snapshot k dst.log dst.board)
    (certificate α υ (Paste.resumed receiver) y)

def physicalAfter (out : Proof Δ (effect k driver g i z j))
    (id₀ : Proof Δ (identityAt k driver g (.unary .succ i)))
    (link : Proof Δ (registration k driver g (.unary .succ i) (Physical.note receiver) u l A B c C D))
    (trip : Proof Δ (flown k driver g i receiver u l A B c C D))
    (match₀ : Proof Δ (alignedAt k α υ driver g i receiver C Y V z j)) :
    Proof Δ (outputTree k α υ driver g i receiver u) := by
  let b := (here k driver g i).board
  let mid := here k driver g (.unary .succ i)
  let ar := archive k (here k driver g (two i)).log
  have result := Proof.conjLeft (.conjRight trip)
  have land := Regularity.landed
    (Proof.conjRight (.conjRight (.conjRight (.conjRight (.conjRight result)))))
  have len := Proof.conjLeft (.conjRight (.conjRight out))
  have bound : Proof Δ (inBoard k mid.board (width k b)) :=
    replaceBound len.symmEq (.refl _) (withinSelf _)
  have lo := asEndpoint id₀ link (Proof.conjLeft match₀)
  have hi := asEndpoint id₀ link (Proof.conjRight match₀)
  have edges := Proof.conjRight (.conjLeft (.conjRight (.conjRight (.conjRight out))))
  have fresh := land.right bound
  exact certify α υ _ _ (Prefix.Check.edge ar (land.left lo.reads.saved) fresh
    (transferLower land lo bound (.conjLeft edges)))
    (Prefix.Check.edge ar fresh (land.left hi.reads.saved) (transferUpper land hi bound (.conjRight edges)))

end Control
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
