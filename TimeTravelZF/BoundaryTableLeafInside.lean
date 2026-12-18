import TimeTravelZF.BoundaryTripleIssue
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

namespace Fixed

def insideBirth (N p c i f e : Term n) (ok : Proof Δ (Frame.inside k b x j)) :
    Proof Δ (Frame.inside k (afterBirth k N p b c (tag i f e)) x j) := by
  have hx := Proof.conjLeft (Proof.conjRight ok)
  have levelEq := Frame.levelOfPrefix (t := afterBirth k N p b c (tag i f e)) hx
    (fun hit => Frame.birthSlot N p c i f e hit)
  exact .conjIntro (.conjLeft ok) (.conjIntro
    (replaceBound (widthAfter k N p b c i f e).symmEq (.refl _) (withinNext hx))
    (replaceBound (.refl _) levelEq.symmEq (.conjRight (.conjRight ok))))

def insidePair (sw : Proof Δ (ChoiceBatch.switched k driver g i a))
    (ok : Proof Δ (Frame.inside k (here k driver g i).board x j)) :
    Proof Δ (Frame.inside k (here k driver g (.unary .succ i)).board x j) := by
  let src := here k driver g i
  let N := (header g).budget
  let b := debit src.board
  let u := Series.body k N src.log b a 1
  have one := insideBirth N src.log (Series.flag 0) a .one
    (.binary (Machine.upperEdges k) b a) (Frame.atDebit ok)
  have two := insideBirth N (Series.logAt k N src.log b a 1) (Series.flag 1) a .one
    (.binary (Machine.upperEdges k) u a) one
  have eq := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight sw)))
  exact .conjIntro (.conjLeft two) (.conjIntro
    (replaceBound (mapOne (Machine.width k) eq).symmEq (.refl _) (.conjLeft (.conjRight two)))
    (replaceBound (.refl _) (mapTwo (Machine.level k) eq (.refl x)).symmEq (.conjRight (.conjRight two))))

def insideCut (now : Proof Δ (current k (compile k driver) g i))
    (tick : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))))
    (fuel : Proof Δ (nonzeroTerm (Frame.fuel (here k driver g i).board)))
    (ready : Proof Δ (ChoiceBatch.prepared k driver g i f l r))
    (ok : Proof Δ (Frame.inside k (here k driver g i).board x j)) :
    Proof Δ (Frame.inside k (here k driver g (two i)).board x j) := by
  have draw := Command.draw now tick (Frame.paid fuel)
    (roofPlan _ (i := .zero) (fitOfGap (zeroAdd _)))
  have eq := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight draw)))
  exact insidePair (.conjLeft (.conjLeft (.conjRight ready))) (Frame.afterDrawAt eq ok)

end Fixed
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
