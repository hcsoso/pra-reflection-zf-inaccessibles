import TimeTravelZF.BoundaryTableChild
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

def landedLive (done : Proof Δ (delivered k driver g i table f t w m u l A B c C D))
    (env : Proof Δ (Env.live (width k u) (Env.obj w))) :
    let dst := here k driver g (.unary .succ i)
    Proof Δ (.conj (Env.live (width k dst.board) (Env.obj w)) (.eq dst.grade (Denials.rank f))) := by
  have step := Proof.conjLeft (Proof.conjLeft (Proof.conjRight (Proof.conjLeft done)))
  have tail := Proof.conjRight (Proof.conjRight (Proof.conjRight step))
  have landed := Regularity.landed (Proof.conjRight (Proof.conjRight tail))
  exact .conjIntro (landed.left env) (.conjLeft tail)

def childState (k depth : Nat) (driver : Program 3) (g i f w : Term n) :=
  let dst := here k driver g (two (two (two (two (two i)))))
  let v := Env.extended false w (pointAtReturn k driver g i)
  Formula.conj (Env.live (width k dst.board) (Env.obj v))
    (.conj (Internal.lower (size (Env.obj v)) (.numeral (depth+1)))
      (.eq dst.grade (Denials.rank f)))

set_option maxHeartbeats 1000000 in
def returnedState {ann₁ kids₁ : Term n}
    (state : Proof Δ (flightResult k driver p i table pc f l o h Z U log w ctx xs cs ann kids a b ann₁ kids₁ d m X))
    (result : Proof Δ (arrivalAtGrade F k driver (SourceBudget.input k p) i table pc f l o h w ctx xs a b))
    (data : Proof Δ (obtained k driver (SourceBudget.input k p) i w a b))
    (room : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral depth)))
    (tick : Proof Δ (.eq (inputAt k driver (SourceBudget.input k p) (two (two i))) (askDraw (Permanent.roof .zero)))) :
    Proof Δ (childState k depth driver (SourceBudget.input k p) i F w) := by
  let g := SourceBudget.input k p
  let j := two (two i)
  let mid := here k driver g (.unary .succ j)
  let N := (header g).budget
  let base := debit mid.board
  let u := Series.body k N mid.log base .zero 1
  have start := Proof.conjRight (Proof.conjLeft state)
  have ok := Proof.conjLeft (Proof.conjLeft start)
  have kept := Proof.conjRight (Proof.conjRight (Proof.conjRight start))
  have funds := Proof.conjLeft (Proof.conjRight kept)
  have rest := Proof.conjRight (Proof.conjRight kept)
  have env := Proof.conjLeft (Proof.conjRight rest)
  have now := Proof.conjLeft (Control.recover ok)
  have early := replaceBound (progressWidth now tick (.conjLeft funds)).symmEq (.refl _) (withinNext env)
  have saved : Proof Δ (Env.live (width k u) (Env.obj w)) :=
    replaceBound (widthAfter k N mid.log base (Series.flag 0) .zero .one
      (.binary (Machine.upperEdges k) base .zero)).symmEq (.refl _) (withinNext early)
  have back := landedLive result saved
  let dst := here k driver g (two (two (two j)))
  let y := pointAtReturn k driver g i
  have self := Proof.conjLeft (Proof.conjRight data)
  have pos := replaceBound (Prefix.Check.countEq (archive k dst.log) k dst.board) (.refl _) (Proof.conjLeft self)
  have eq := (mapOne Lists.size (Proof.conjLeft (Env.extendEq (Δ := Δ) false w y))).eqTrans (sizeCons _ _)
  exact .conjIntro (Env.objectLive (.conjLeft back) pos)
    (.conjIntro (replaceBound eq.symmEq (.refl _) (incBound room)) (.conjRight back))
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
