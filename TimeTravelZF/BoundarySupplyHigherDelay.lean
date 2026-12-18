import TimeTravelZF.BoundarySupplyHigherPersist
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

def delayLaw (k α υ : Nat) (Γ : Aux.Ctx) (driver : Program 3)
    (p i d table pc l q log L w xs ann kids cs h j r receiver : Term n) :=
  let g := SourceBudget.input k p
  let ctx := val (Source.Quote.contextP (forkContext α υ Γ))
  let F := formulaAt (n := n) α υ
  let next := extendedLog k driver g i pc F l log w xs ctx ann kids
  let page := ChoiceBatch.savedAt k driver g (.unary .succ i) .zero
  let labels := Waiting.pad (saveLabels L h j r) (here k driver g d).log
  Formula.imp (Inputs.passes (checkCode k (compile k driver)) d g)
    (.imp (Internal.lower d (two i))
    (.imp (launched k driver g i table pc F l q log L w xs ctx ann kids cs h j r)
    (.imp (.eq (Cert.pointer receiver) (cutPacket k driver g i pc F l log w xs ctx ann kids))
      (beforeFork k α υ Γ driver g d q next labels receiver page xs cs))))

def delayFork (α υ : Nat) (Γ : Aux.Ctx)
    (ok : Proof Δ (Inputs.passes (checkCode k (compile k driver)) d (SourceBudget.input k p)))
    (le : Proof Δ (Internal.lower d (two i)))
    (old : Proof Δ (launched k driver (SourceBudget.input k p) i table pc (formulaAt α υ) l q log L w xs
      (val (Source.Quote.contextP (forkContext α υ Γ))) ann kids cs h j r))
    (eq : Proof Δ (.eq (Cert.pointer receiver) (cutPacket k driver (SourceBudget.input k p) i pc
      (formulaAt α υ) l log w xs (val (Source.Quote.contextP (forkContext α υ Γ))) ann kids))) :
    let g := SourceBudget.input k p
    let ctx := val (Source.Quote.contextP (forkContext α υ Γ))
    let next := extendedLog k driver g i pc (formulaAt α υ) l log w xs ctx ann kids
    let page := ChoiceBatch.savedAt k driver g (.unary .succ i) .zero
    let labels := Waiting.pad (saveLabels L h j r) (here k driver g d).log
    Proof Δ (beforeFork k α υ Γ driver g d q next labels receiver page xs cs) := by
  let g := SourceBudget.input k p
  have early := Proof.impElim (Inputs.monotone (checkCode k (compile k driver)) (two i) g
    (.binary .sub d (two i))) ((mapTwo (Inputs.check _) le (.refl g)).eqTrans ok)
  have call := Proof.conjLeft (.conjRight old)
  have reg := Proof.conjLeft (.conjRight call)
  have hit := Proof.conjLeft (.conjRight (.conjRight (.conjRight reg)))
  have saved := forkAtCut α υ Γ old eq
  exact .conjRight (Waiting.persist ok le (.conjRight (recover early)) hit saved)

def delayLawProof (k α υ : Nat) (Γ : Aux.Ctx) (driver : Program 3)
    (p i d table pc l q log L w xs ann kids cs h j r receiver : Term n) :
    Proof Δ (delayLaw k α υ Γ driver p i d table pc l q log L w xs ann kids cs h j r receiver) := by
  unfold delayLaw
  dsimp only
  repeat apply Proof.impIntro
  exact delayFork α υ Γ (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def delayInPRA (k α υ : Nat) (Γ : Aux.Ctx) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (delayLaw k α υ Γ driver
      (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9)
      (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact delayLawProof k α υ Γ driver _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
