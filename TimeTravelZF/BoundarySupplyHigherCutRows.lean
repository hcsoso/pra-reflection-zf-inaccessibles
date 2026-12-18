import TimeTravelZF.BoundarySupplyHigherPairSave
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


def saveLabels (L h j r : Term n) := savedPage (savedPage (savedPage L h) j) r

def cutRows (k : Nat) (driver : Program 3) (g i table pc F l q log L w xs ctx ann kids cs h j r : Term n) :=
  let dst := here k driver g (two i)
  let N := (header g).budget
  let u := ChoiceBatch.savedAt k driver g (.unary .succ i) .zero
  let note := newNote k driver g i pc l w xs
  let next := extendedLog k driver g i pc F l log w xs ctx ann kids
  let labels := saveLabels L h j r
  Formula.conj (newCall k driver g i table pc F l log w xs ctx ann kids)
    (.conj (pageRows k N q dst.log u next labels (Context.resume note) ctx xs cs)
      (bundle k N q dst.log dst.board next labels w ctx xs cs))

def logBundle (a : Term n) (old : Proof Δ (bundle k N q p b log L w ctx xs cs)) :
    Proof Δ (bundle k N q p b (Travel.snoc log a) L w ctx xs cs) := by
  have rest := Proof.conjRight old
  have data := Proof.conjRight rest
  exact .conjIntro (.conjLeft old) (.conjIntro (.conjLeft rest)
    (.conjIntro (.conjLeft data) (extendRows a (.conjRight data))))

def captureCut (ann kids h j r : Term n)
    (now : Proof Δ (current k (compile k driver) g i))
    (tick : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))))
    (choose : Proof Δ (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero)))
    (site : Proof Δ (Placement.part table pc (cutCell F ctx l R)))
    (funds : Proof Δ (SourceBudget.funds (header g).budget (here k driver g i).board
      (cutCell F ctx l R)))
    (env : Proof Δ (Env.live (width k (here k driver g i).board) (Env.obj w)))
    (old : Proof Δ (bundle k (header g).budget q (here k driver g i).log
      (here k driver g i).board log L w ctx xs cs)) :
    Proof Δ (cutRows k driver g i table pc F l q log L w xs ctx ann kids cs h j r) := by
  have call := OrdinaryCall.arm log xs ctx ann kids now tick choose site funds env
  have ready := ChoiceBatch.prepare now tick choose (.refl _) funds
  have plan := roofPlan (k := k) (Δ := Δ) (debit (here k driver g i).board)
    (i := .zero) (fitOfGap (zeroAdd _))
  have step := Command.draw now tick (Frame.paid (Ordinary.live (.conjLeft funds))) plan
  have first := bundleDraw h step old
  have both := pairSave j r (.conjLeft (.conjLeft (.conjRight ready))) first
  have page := Proof.conjLeft both
  have data := Proof.conjLeft call
  have frame := Proof.conjLeft (.conjRight (.conjRight (.conjRight data)))
  let note := newNote k driver g i pc l w xs
  let record := Links.target note (reference log F ctx ann kids)
  exact .conjIntro call (.conjIntro
    (.conjIntro (.conjLeft page) (resumeRows frame (extendRows record (.conjRight page))))
    (logBundle record (.conjRight both)))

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
