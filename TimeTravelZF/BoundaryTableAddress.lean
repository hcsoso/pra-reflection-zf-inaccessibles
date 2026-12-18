import TimeTravelZF.BoundaryTableCount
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

open OrdinaryCall.Copy (packetNote)
def sendIndex (k : Nat) (base x : Term n) :=
  Term.binary (Machine.Trip.shift k) x (savedCount k base)

def sendLocations (q A B c C D : Term n)
    (old : Proof Δ (locations t x z j))
    (count : Proof Δ (.eq (Merge.count v) (savedCount k b))) :
    Proof Δ (locations (packetNote k v q t A B c C D)
      (sendIndex k b x) (sendIndex k b z) j) := by
  have note := Proof.refl (Δ := Δ) (packetNote k v q t A B c C D)
  exact .conjIntro ((leftField note).eqTrans (mapTwo (Machine.Trip.shift k) (.conjLeft old) count))
    (.conjIntro ((leftField (rightField note)).eqTrans
      (mapTwo (Machine.Trip.shift k) (.conjLeft (.conjRight old)) count))
      ((leftField (rightField (rightField note))).eqTrans (.conjRight (.conjRight old))))

def twiceIndex (k : Nat) (base x : Term n) :=
  sendIndex k base (sendIndex k (afterCutWidth base) x)

def serviceCommand (k : Nat) (base f : Term n) :=
  let start := afterCutWidth (afterCutWidth base)
  let key := Term.unary .succ start
  let mark := twiceIndex k base (two start)
  askTrip (twiceIndex k base key) mark mark key (Denials.rank f)

def readService (f : Term n)
    (old : Proof Δ (locations t (.unary .succ (afterCutWidth (afterCutWidth x)))
      (two (afterCutWidth (afterCutWidth x))) (.unary .succ (afterCutWidth (afterCutWidth x)))))
    (first : Proof Δ (.eq (Merge.count u) (savedCount k (afterCutWidth x))))
    (second : Proof Δ (.eq (Merge.count v) (savedCount k x)))
    (q₁ q₂ A B c C D : Term n) :
    let note := packetNote k u q₁ t A B c C D
    let finalNote := packetNote k v q₂ note A B (remaining c q₁) (translated k u C) (translated k u D)
    Proof Δ (.eq (OrdinaryCall.request finalNote f) (serviceCommand k x f)) := by
  have fields := sendLocations q₂ A B (remaining c q₁) (translated k u C) (translated k u D)
    (sendLocations q₁ A B c C D old first) second
  have key := Proof.conjLeft fields
  have mark := Proof.conjLeft (Proof.conjRight fields)
  have origin := Proof.conjRight (Proof.conjRight fields)
  exact mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode key (mapTwo .pairCode mark (mapTwo .pairCode mark origin))))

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
