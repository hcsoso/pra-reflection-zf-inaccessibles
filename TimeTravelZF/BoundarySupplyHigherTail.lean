import TimeTravelZF.BoundarySupplyHigherLift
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


def dropOne (A : Aux.F) (Γ : Aux.Ctx)
    (old : Proof Δ (aligned N p s log L w (val (Source.Quote.contextP (A :: Γ))) xs cs)) :
    Proof Δ (aligned N p s log L w (val (Source.Quote.contextP Γ)) (tl xs) (tl cs)) := by
  have e := Library.Encode.cons (Library.Encode.ident (Δ := Δ) (Source.Quote.form A))
    (Library.Encode.ident (Source.Quote.contextP Γ))
  have split := reindexContext e.symmEq old
  have first := Proof.conjLeft split
  have ex := Cert.Vault.Rows.decompose (Proof.conjLeft first)
  have ec := Cert.Vault.Rows.decompose (Proof.conjLeft (Proof.conjRight first))
  have r₁ := Proof.conjRight split
  have r₂ := Proof.conjRight r₁
  have r₃ := Proof.conjRight r₂
  exact .conjIntro (Cert.Vault.Rows.tail (Cert.Vault.Rows.rewrite (.refl _) ex ec first))
    (.conjIntro (Cert.Vault.Rows.tail (Cert.Vault.Rows.rewrite (.refl _) ex ec (.conjLeft r₁)))
    (.conjIntro (Cert.Vault.Rows.tail (Cert.Vault.Rows.rewrite (.refl _) ex ec (.conjLeft r₂)))
    (.conjIntro (Cert.Vault.Rows.tail (Cert.Vault.Rows.rewrite (.refl _) ex ec (.conjLeft r₃)))
      (Cert.Vault.Rows.tail (Cert.Vault.Rows.rewrite (.refl _) ex ec (.conjRight r₃))))))

def dropFork (x : Term n) := tl (tl x)

def forkRows (k α υ : Nat) (Γ : Aux.Ctx) (driver : Program 3) (g i q log L receiver X Y : Term n) :=
  aligned (header g).budget q (landed k driver g i) log L (Paste.resumed receiver)
    (val (Source.Quote.contextP (forkContext α υ Γ))) X Y

def liftedTail (k : Nat) (Γ : Aux.Ctx) (driver : Program 3) (g i receiver X Y : Term n) :=
  ObjectLift.lifted (Paste.resumed receiver) (TreeScan.lhs (sentValue k driver g i receiver))
    (dropFork X) (dropFork Y) Γ

def fromFork (α υ : Nat) (Γ : Aux.Ctx)
    (old : Proof Δ (forkRows k α υ Γ driver g i q log L receiver X Y)) :
    Proof Δ (liftedRows k Γ driver g i q log L receiver (dropFork X)
      (liftedTail k Γ driver g i receiver X Y)) := by
  have first := dropOne (higher α υ).neg.neg ((instanceForm α υ).neg :: Γ) old
  have tail := dropOne (instanceForm α υ).neg Γ first
  exact liftAll (TreeScan.lhs (sentValue k driver g i receiver)) Γ tail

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
