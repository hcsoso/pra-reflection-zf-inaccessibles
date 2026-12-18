import TimeTravelZF.BoundaryTablePathLaw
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

def cutLive (now : Proof Δ (current k (compile k driver) g i))
    (tick : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))))
    (ok : Proof Δ (Ordinary.entry (here k driver g i).board h))
    (step : Proof Δ (ChoiceBatch.switched k driver g (.unary .succ i) .zero))
    (env : Proof Δ (Env.live (width k (here k driver g i).board) (Env.obj w))) :
    Proof Δ (Env.live (width k (here k driver g (two i)).board) (Env.obj w)) := by
  let mid := here k driver g (.unary .succ i)
  let N := (header g).budget
  let b := debit mid.board
  let u := Series.body k N mid.log b .zero 1
  have early := replaceBound (progressWidth now tick ok).symmEq (.refl _) (withinNext env)
  have first : Proof Δ (Env.live (width k u) (Env.obj w)) :=
    replaceBound (widthAfter k N mid.log b (Series.flag 0) .zero .one
      (.binary (Machine.upperEdges k) b .zero)).symmEq (.refl _) (withinNext early)
  have out := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight step)))
  have eq := (mapOne (Machine.width k) out).eqTrans
    (widthAfter k N (Series.logAt k N mid.log b .zero 1) u (Series.flag 1) .zero .one
      (.binary (Machine.upperEdges k) u .zero))
  exact replaceBound eq.symmEq (.refl _) (withinNext first)

def cutStep (k : Nat) (driver : Program 3) (g i table pc F l R ctx w x z : Term n) :=
  let dst := here k driver g (two i)
  Formula.conj (drawCut k driver g i)
    (.conj (ChoiceBatch.switched k driver g (.unary .succ i) .zero)
    (.conj (Placement.part table (.binary skipLeft pc l) R)
    (.conj (SourceBudget.funds (header g).budget dst.board R)
    (.conj (Env.live (width k dst.board) (Env.obj w))
    (.conj (.eq dst.grade (here k driver g i).grade)
    (.conj (edgeAt k driver g (two i) x z)
      (Placement.part table pc (cutCell F ctx l R))))))))

def forwardCut (now : Proof Δ (current k (compile k driver) g i))
    (tick : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))))
    (choose : Proof Δ (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero)))
    (site : Proof Δ (Placement.part table pc (cutCell F ctx l R)))
    (paid : Proof Δ (SourceBudget.funds (header g).budget (here k driver g i).board (cutCell F ctx l R)))
    (env : Proof Δ (Env.live (width k (here k driver g i).board) (Env.obj w)))
    (edge : Proof Δ (edgeAt k driver g i x z)) :
    Proof Δ (cutStep k driver g i table pc F l R ctx w x z) := by
  have ready := ChoiceBatch.prepare now tick choose (.refl _) paid
  have step := Proof.conjLeft (Proof.conjLeft (Proof.conjRight ready))
  have fuel := Ordinary.live (Proof.conjLeft paid)
  have plan := roofPlan (k := k) (Δ := Δ) (debit (here k driver g i).board)
    (i := .zero) (fitOfGap (zeroAdd _))
  have draw := Command.draw now tick (Frame.paid fuel) plan
  have right := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight ready)))
  exact .conjIntro draw (.conjIntro step (.conjIntro (Placement.cut site).right
    (.conjIntro right (.conjIntro (cutLive now tick (.conjLeft paid) step env)
    (.conjIntro (cutGrade tick choose fuel) (.conjIntro (pairEdge step (drawEdge draw edge)) site))))))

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
