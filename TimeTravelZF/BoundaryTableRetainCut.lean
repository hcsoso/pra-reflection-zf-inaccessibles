import TimeTravelZF.BoundaryTableRetention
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

namespace Retention

def active (k : Nat) (driver : Program 3) (g i table log w ctx xs cs : Term n) :=
  let src := here k driver g i
  both (header g).budget table (snapshot k src.log src.board) log w ctx xs cs

def page (k : Nat) (driver : Program 3) (g i table log w ctx xs cs u : Term n) :=
  both (header g).budget table (snapshot k (here k driver g i).log u) log w ctx xs cs

def draw (step : Proof Δ (drawn k driver g i y j a e))
    (old : Proof Δ (active k driver g i table log w ctx xs cs)) :
    Proof Δ (active k driver g (.unary .succ i) table log w ctx xs cs) := by
  have eq := Proof.conjRight (Proof.conjRight (Proof.conjRight step))
  exact moved (Paste.viewEq k (.conjLeft eq) (.conjRight eq))
    (addRows (header g).budget .zero j a e (debitRows old))

def switch (step : Proof Δ (ChoiceBatch.switched k driver g i a))
    (old : Proof Δ (active k driver g i table log w ctx xs cs)) :
    Proof Δ (.conj (active k driver g (.unary .succ i) table log w ctx xs cs)
      (page k driver g (.unary .succ i) table log w ctx xs cs (ChoiceBatch.savedAt k driver g i a))) := by
  let now := here k driver g i
  let N := (header g).budget
  let base := debit now.board
  let u := Series.body k N now.log base a 1
  have first := addRows N (Series.flag 0) a .one (.binary (Machine.upperEdges k) base a) (debitRows old)
  have second := addRows N (Series.flag 1) a .one (.binary (Machine.upperEdges k) u a) first
  have eq := Proof.conjRight (Proof.conjRight (Proof.conjRight step))
  exact .conjIntro (moved (Paste.viewEq k (.conjLeft eq) (.conjRight eq)) second)
    (archive _ first (Direct.save step (.conjLeft old)))

def cut (now : Proof Δ (current k (compile k driver) g i))
    (tick : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))))
    (paid : Proof Δ (Ordinary.entry (here k driver g i).board h))
    (step : Proof Δ (ChoiceBatch.switched k driver g (.unary .succ i) .zero))
    (old : Proof Δ (active k driver g i table log w ctx xs cs)) :
    Proof Δ (.conj (active k driver g (two i) table log w ctx xs cs)
      (page k driver g (two i) table log w ctx xs cs (ChoiceBatch.savedAt k driver g (.unary .succ i) .zero))) := by
  have plan := roofPlan (k := k) (Δ := Δ) (debit (here k driver g i).board)
    (i := .zero) (fitOfGap (zeroAdd _))
  exact switch step (draw (Command.draw now tick (Frame.paid (Ordinary.live paid)) plan) old)

def back (old : Proof Δ (page k driver g i table log w ctx xs cs u))
    (done : Proof Δ (delivered k driver g (.unary .succ (two i)) table f t w m u l A B c C D)) :
    Proof Δ (active k driver g (two (two i)) table log w ctx xs cs) := by
  have ok := Inputs.previous (Proof.conjLeft (Proof.conjLeft done))
  have step := Proof.conjLeft (Proof.conjLeft (Proof.conjRight (Proof.conjLeft done)))
  have kept := Waiting.keep ok (withinNext (withinNext (withinNext (withinSelf i)))) (Proof.conjLeft old)
  have data := Proof.conjRight (Proof.conjRight step)
  have out := Proof.conjRight (Proof.conjRight (Proof.conjRight data))
  exact moved (Paste.viewEq k (.conjLeft data) out)
    (thawRows _ _ _ _ _ _ (archive _ old kept))

end Retention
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
