import TimeTravelZF.BoundarySupplyCoverCut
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

open Theory.Compile
open Aux.Boundary

def rootComplete (k : Nat) (driver : Program 3) (p : Term n) :
    Proof Δ (complete .zero (rootNote k driver p) (rootRef k) single) := by
  apply sealContext _ (payloadEq _ _ _ _ _ _ _ _ _ _ _)
  apply positive _ _ _ _ _ (empty _ _)
  apply Proof.impIntro
  let formula : Term n := ClosedUse.form (hypothesis k)
  have raw : Proof Δ (.eq formula (tagTerm 10 (ClosedUse.form (tower (localCollect 0) k)))) :=
    fixedEq 10 (p := Source.Quote.form (tower (localCollect 0) k))
      (xs := Fin.cases .zero (Fin.cases .zero Fin.elim0)) (.refl _)
  have tag := (Ledger.headEqOf raw).eqTrans (headEq _ _)
  exact .impElim (Travel.Anchor.distinct 10 8 (by decide))
    ((PRA.under _ tag).symmEq.eqTrans assumeEq)

def rootInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.conj (rootLaw k driver (.var 0))
      (complete .zero (rootNote k driver (.var 0)) (rootRef k) single))) :=
  .allIntro (.conjIntro (rootLawProof _ _ _) (rootComplete _ _ _))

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
