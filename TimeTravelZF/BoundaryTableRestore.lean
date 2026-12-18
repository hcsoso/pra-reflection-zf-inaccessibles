import TimeTravelZF.BoundaryTableAnswer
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
variable {t₁ u₁ l₁ A₁ B₁ c₁ C₁ D₁ : Term n}

def copiedLeft (k : Nat) (v q t A B c C D : Term n) :
    Proof Δ (.eq (Annotation.left (packetNote k v q t A B c C D)) (Annotation.left t)) :=
  .conjLeft (Support.Check.header _ _ _ _ _ _ _ _ _ _ _)

def returnedFunds
    (result : Proof Δ (served k driver g i table f t w u l A B c C D
      t₁ u₁ l₁ A₁ B₁ c₁ C₁ D₁ T v L I J E P Q))
    (eq : Proof Δ (.eq (Annotation.left t) h)) :
    Proof Δ (SourceBudget.funds (header g).budget (here k driver g (two (two i))).board h) := by
  let q := ChoiceBatch.pasteData (header g).budget (markDot t₁) (Annotation.origin t₁) l₁ A₁ B₁ c₁ C₁ D₁
  let q' := ChoiceBatch.pasteData (header g).budget (markDot T) (Annotation.origin T) L I J E P Q
  let first := packetNote k u₁ q t A B c C D
  have second := copiedLeft (Δ := Δ) k v q' first A B (remaining c q) (translated k u₁ C) (translated k u₁ D)
  have addr := second.eqTrans ((copiedLeft k u₁ q t A B c C D).eqTrans eq)
  exact moveFunds addr (.conjRight (.conjRight (.conjRight (.conjLeft result))))

def restorePage
    (old : Proof Δ (stored k driver g i table log w ctx xs cs u))
    (done : Proof Δ (delivered k driver g (.unary .succ (two i)) table f t w m u l A B c C D)) :
    Proof Δ (rows k driver g (two (two i)) table log w ctx xs cs) := by
  have ok := Inputs.previous (Proof.conjLeft (Proof.conjLeft done))
  have step := Proof.conjLeft (Proof.conjLeft (Proof.conjRight (Proof.conjLeft done)))
  exact land step (Waiting.keep ok (withinNext (withinNext (withinNext (withinSelf i)))) old)

def restoreCut (ann kids : Term n)
    (ok : Proof Δ (Inputs.passes (checkCode k (compile k driver)) i (SourceBudget.input k p)))
    (tick : Proof Δ (.eq (inputAt k driver (SourceBudget.input k p) i) (askDraw (Permanent.roof .zero))))
    (choose : Proof Δ (.eq (inputAt k driver (SourceBudget.input k p) (.unary .succ i)) (askPair .zero)))
    (site : Proof Δ (Placement.part table pc (cutCell F ctx l R)))
    (funds : Proof Δ (SourceBudget.funds (header (SourceBudget.input k p)).budget
      (here k driver (SourceBudget.input k p) i).board (cutCell F ctx l R)))
    (env : Proof Δ (Env.live (width k (here k driver (SourceBudget.input k p) i).board) (Env.obj w)))
    (fit : Proof Δ (WidthScan.valid (cutCell F ctx l R) (size (Env.obj w))))
    (old : Proof Δ (rows k driver (SourceBudget.input k p) i table log w ctx xs cs))
    (done : Proof Δ (delivered k driver (SourceBudget.input k p) (.unary .succ (two (two i))) table f t w m
      (ChoiceBatch.savedAt k driver (SourceBudget.input k p) (.unary .succ i) .zero) l₁ A B c C D)) :
    let g := SourceBudget.input k p
    let next := extendedLog k driver g i pc F l log w xs ctx ann kids
    Proof Δ (.conj (Placement.part table (.unary .succ pc) l)
      (rows k driver g (two (two (two i))) table next w ctx xs cs)) :=
  .conjIntro (Placement.cut site).left
    (restorePage (.conjRight (store ann kids ok tick choose site funds env fit old)) done)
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
