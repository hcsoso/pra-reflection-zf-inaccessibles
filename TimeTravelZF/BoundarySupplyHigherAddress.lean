import TimeTravelZF.BoundarySupplyHigherRebind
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

namespace Waiting

def retrieve (ok : Proof Δ (Inputs.passes (checkCode k (compile k driver)) j (SourceBudget.input k p)))
    (le : Proof Δ (Internal.lower j i))
    (e : Proof Δ (.eq H (Travel.cat log a)))
    (idx : Proof Δ (.eq (Links.number R) (Links.number r)))
    (old : Proof Δ (armed k driver (SourceBudget.input k p) i table log f x t r w m u l A B c C D))
    (now : Proof Δ (armed k driver (SourceBudget.input k p) j table H F y T R W M v b I J E P Q))
    (rows : Proof Δ (pageRows k N q (here k driver (SourceBudget.input k p) i).log
      u log L (Context.resume t) ctx xs cs)) :
    let dst := (here k driver (SourceBudget.input k p) j).log
    Proof Δ (pageRows k N q dst v H (pad L dst) (Context.resume T) ctx xs cs) := by
  let g := SourceBudget.input k p
  have early := Proof.impElim (Inputs.monotone (checkCode k (compile k driver)) i g
    (.binary .sub j i)) ((mapTwo (Inputs.check _) le (.refl g)).eqTrans ok)
  have reg := Proof.conjLeft (.conjRight old)
  have hit := Proof.conjLeft (.conjRight (.conjRight (.conjRight reg)))
  have kept := persist ok le (.conjRight (recover early)) hit rows
  exact relocate e (sameBoard e idx old now) (.conjRight kept)

end Waiting

def recoverFork (α υ : Nat) (Ξ : Aux.Ctx)
    (ok : Proof Δ (Inputs.passes (checkCode k (compile k driver)) d (SourceBudget.input k p)))
    (le : Proof Δ (Internal.lower d (two i)))
    (old : Proof Δ (launched k driver (SourceBudget.input k p) i table pc (formulaAt α υ) l q log L w xs
      (val (Source.Quote.contextP (forkContext α υ Ξ))) ann kids cs h j r))
    (e : Proof Δ (.eq H (Travel.cat (extendedLog k driver (SourceBudget.input k p) i pc
      (formulaAt α υ) l log w xs (val (Source.Quote.contextP (forkContext α υ Ξ))) ann kids) a)))
    (now : Proof Δ (ready k driver (SourceBudget.input k p) d table H (formulaAt α υ) x Y W v b I J E P Q))
    (idx : Proof Δ (.eq (Links.number (entryRef Y)) (size log))) :
    let g := SourceBudget.input k p
    let labels := Waiting.pad (saveLabels L h j r) (here k driver g d).log
    Proof Δ (beforeFork k α υ Ξ driver g d q H labels (caller Y) v xs cs) := by
  have call := Proof.conjLeft (.conjRight old)
  have rows := Proof.conjLeft (.conjRight (.conjRight old))
  let ctx : Term n := val (Source.Quote.contextP (forkContext α υ Ξ))
  have loc : Proof Δ (.eq (Links.number (reference log (formulaAt α υ) ctx ann kids)) (size log)) :=
    pairFields.left _ _
  exact Waiting.retrieve ok le e (idx.eqTrans loc.symmEq) call (.conjRight now) rows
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
