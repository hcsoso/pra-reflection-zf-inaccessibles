import TimeTravelZF.BoundarySupplyHigherSent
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


def changeContext {test : Program 2} (eq : Proof Δ (.eq f ctx))
    (old : Proof Δ (Inputs.aligned test s ctx xs cs)) :
    Proof Δ (Inputs.aligned test s f xs cs) := by
  have len := mapOne Lists.size eq
  have data := mapTwo .pairCode (.refl s) (mapTwo .pairCode eq (.refl (pair xs cs)))
  exact .conjIntro ((Proof.conjLeft old).eqTrans len.symmEq)
    (.conjIntro ((Proof.conjLeft (.conjRight old)).eqTrans len.symmEq)
      ((mapTwo (Inputs.check (Inputs.inspect test)) len data).eqTrans (.conjRight (.conjRight old))))

def reindexContext (eq : Proof Δ (.eq f ctx))
    (old : Proof Δ (aligned N p s log L w ctx xs cs)) :
    Proof Δ (aligned N p s log L w f xs cs) := by
  have r₁ := Proof.conjRight old
  have r₂ := Proof.conjRight r₁
  have r₃ := Proof.conjRight r₂
  exact .conjIntro (changeContext eq (.conjLeft old))
    (.conjIntro (changeContext eq (.conjLeft r₁))
    (.conjIntro (changeContext eq (.conjLeft r₂))
    (.conjIntro (changeContext eq (.conjLeft r₃)) (changeContext eq (.conjRight r₃)))))

def liftedRows (k : Nat) (Γ : Aux.Ctx) (driver : Program 3) (g i q log L receiver X Y : Term n) :=
  aligned (header g).budget q (landed k driver g i) log L (childFrame k driver g i receiver)
    (val (Source.Quote.contextP (Γ.map Aux.F.lift))) X Y

def childRows (k α υ : Nat) (Γ : Aux.Ctx) (driver : Program 3)
    (g i q log L receiver u X Y : Term n) :=
  aligned (header g).budget q (landed k driver g i) log L (childFrame k driver g i receiver)
    (val (Source.Quote.contextP (nextContext α υ Γ)))
    (three (TreeScan.rhs (sentValue k driver g i receiver)) X)
    (three (TreeScan.lhs (sentTree k α υ driver g i receiver u)) Y)

def enterChild {Ξ : Aux.Ctx}
    (out : Proof Δ (effect k driver g i (pt w (.numeral α)) (pt w (.numeral υ))))
    (reg : Proof Δ (registration k driver g i (Physical.note (TreeScan.rhs t)) u l A B c C D))
    (eq : Proof Δ (.eq (Physical.source (TreeScan.rhs t)) (formulaAt α₀ υ₀)))
    (done : Proof Δ (Higher.result k α υ α₀ υ₀ driver g i q log L w x t u l A B c C D))
    (tail : Proof Δ (liftedRows k Ξ driver g i q log L (TreeScan.rhs t) X Y)) :
    Proof Δ (childRows k α₀ υ₀ Ξ driver g i q log L (TreeScan.rhs t) u X Y) :=
  reindexContext (atomsEq α₀ υ₀ Ξ) (enterHigher eq (checkedReturn out reg eq done) tail)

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
