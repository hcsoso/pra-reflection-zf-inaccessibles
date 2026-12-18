import TimeTravelZF.BoundarySupplyHigherMove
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


def moveBase {op : Program 2} (eq : Proof Δ (.eq v s))
    (old : Proof Δ (Inputs.aligned op s ctx xs cs)) :
    Proof Δ (Inputs.aligned op v ctx xs cs) :=
  .conjIntro (.conjLeft old) (.conjIntro (.conjLeft (.conjRight old))
    ((mapTwo (Inputs.check (Inputs.inspect op)) (.refl _) (mapTwo .pairCode eq (.refl _))).eqTrans
      (.conjRight (.conjRight old))))

def moveAligned (eq : Proof Δ (.eq v s)) (old : Proof Δ (aligned N q s log L w ctx xs cs)) :
    Proof Δ (aligned N q v log L w ctx xs cs) := by
  have base := mapTwo .pairCode (mapTwo .pairCode (.refl N) (mapTwo .pairCode (.refl q)
    (mapTwo .pairCode eq (.refl log)))) (.refl w)
  have labels := mapTwo .pairCode (.refl L) eq
  have r₁ := Proof.conjRight old
  have r₂ := Proof.conjRight r₁
  have r₃ := Proof.conjRight r₂
  exact .conjIntro (moveBase base (.conjLeft old))
    (.conjIntro (moveBase labels (.conjLeft r₁)) (.conjIntro (moveBase eq (.conjLeft r₂))
      (.conjIntro (moveBase labels (.conjLeft r₃)) (moveBase eq (.conjRight r₃)))))

def savedLanding (step : Proof Δ (Regularity.afterTrip k driver g i x y s r a d u v H))
    (id₀ : Proof Δ (identityAt k driver g i))
    (hit : Proof Δ (Travel.slot (here k driver g i).log B u))
    (len : Proof Δ (.eq (size L) (size (here k driver g i).log)))
    (old : Proof Δ (aligned N q (snapshot k (here k driver g i).log u) log L w ctx xs cs)) :
    let dst := here k driver g (.unary .succ i)
    Proof Δ (aligned N q (snapshot k dst.log dst.board) log L w ctx xs cs) := by
  have pos := extendBound (Grid.inside hit) (incBound (fitOfGap (zeroAdd B)))
  have sync := syncSaved len pos (Identity.page (Proof.conjRight id₀) hit)
  have data := Proof.conjRight (Proof.conjRight step)
  have out := Proof.conjRight (Proof.conjRight (Proof.conjRight data))
  exact moveAligned (Paste.viewEq k (.conjLeft data) out)
    (thawAligned (here k driver g i).board a d v r y sync old)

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
