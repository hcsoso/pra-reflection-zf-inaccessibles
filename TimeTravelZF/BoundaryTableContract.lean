import TimeTravelZF.BoundaryTableOrder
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

open Travel.Birth (boundedEdge)

/-- The left premise uses the order assumption already in the context.
Only the private program counter and proof arrays change. -/
def contracted (k : Nat) (driver : Program 3) (g i table log w ctx xs cs pc a b l : Term n) :=
  let src := here k driver g i
  let s := snapshot k src.log src.board
  let f := joinCode 2 a b
  let new := TreeScan.push f ctx
  let values := TreeScan.push (Inputs.pick ctx xs f) xs
  let trees := TreeScan.push (Inputs.pick ctx cs f) cs
  Formula.conj (Placement.part table (.unary .succ pc) l)
    (.conj (SourceBudget.funds (header g).budget src.board l)
    (.conj (WidthScan.valid l (size (Env.obj w)))
    (.conj (boundedEdge s (pt w a) (pt w b))
    (.conj (rows k driver g i table log w new values trees)
       (Ledger.Physical.aligned s new values trees)))))

def contract (site : Proof Δ (Placement.part table pc (cutCell (joinCode 2 a b) ctx l r)))
    (paid : Proof Δ (SourceBudget.funds (header g).budget (here k driver g i).board
      (cutCell (joinCode 2 a b) ctx l r)))
    (width : Proof Δ (WidthScan.valid (cutCell (joinCode 2 a b) ctx l r) (size (Env.obj w))))
    (old : Proof Δ (rows k driver g i table log w ctx xs cs))
    (good : Proof Δ (Ledger.Physical.aligned (snapshot k (here k driver g i).log
      (here k driver g i).board) ctx xs cs))
    (hit : Proof Δ (mem ctx (joinCode 2 a b))) :
    Proof Δ (contracted k driver g i table log w ctx xs cs pc a b l) := by
  have small := Proof.conjLeft (Proof.conjRight (SourceBudget.cutBounds (.refl _) (Proof.conjRight paid)))
  exact .conjIntro (Placement.cut site).left (.conjIntro (SourceBudget.savedChild paid small (.refl _))
    (.conjIntro (.conjLeft (.conjRight (WidthScan.cutParts width)))
      (.conjIntro (lookupOrder old good hit) (reuse old good hit))))

def contractLaw (k : Nat) (driver : Program 3) (g i table log w ctx xs cs pc a b l r : Term n) :=
  let src := here k driver g i
  let cell := cutCell (joinCode 2 a b) ctx l r
  Formula.imp (Placement.part table pc cell)
    (.imp (SourceBudget.funds (header g).budget src.board cell)
    (.imp (WidthScan.valid cell (size (Env.obj w)))
    (.imp (rows k driver g i table log w ctx xs cs)
    (.imp (Ledger.Physical.aligned (snapshot k src.log src.board) ctx xs cs)
    (.imp (mem ctx (joinCode 2 a b))
      (contracted k driver g i table log w ctx xs cs pc a b l))))))

def contractLawProof (k : Nat) (driver : Program 3) (g i table log w ctx xs cs pc a b l r : Term n) :
    Proof Δ (contractLaw k driver g i table log w ctx xs cs pc a b l r) := by
  repeat apply Proof.impIntro
  exact contract (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def contractInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (contractLaw k driver
      (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6)
      (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact contractLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
