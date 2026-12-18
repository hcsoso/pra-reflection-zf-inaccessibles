import TimeTravelZF.BoundaryTableRight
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

def issue (ann kids : Term n)
    (ok : Proof Δ (Inputs.passes (checkCode k (compile k driver)) i (SourceBudget.input k p)))
    (tick : Proof Δ (.eq (inputAt k driver (SourceBudget.input k p) i) (askDraw (Permanent.roof .zero))))
    (choose : Proof Δ (.eq (inputAt k driver (SourceBudget.input k p) (.unary .succ i)) (askPair .zero)))
    (site : Proof Δ (Placement.part table pc (cutCell F ctx l R)))
    (funds : Proof Δ (SourceBudget.funds (header (SourceBudget.input k p)).budget
      (here k driver (SourceBudget.input k p) i).board (cutCell F ctx l R)))
    (env : Proof Δ (Env.live (width k (here k driver (SourceBudget.input k p) i).board) (Env.obj w)))
    (fit : Proof Δ (WidthScan.valid (cutCell F ctx l R) (size (Env.obj w))))
    (old : Proof Δ (rows k driver (SourceBudget.input k p) i table log w ctx xs cs)) :
    Proof Δ (issued k driver (SourceBudget.input k p) i table pc F l log w xs ctx ann kids cs R) := by
  let g := SourceBudget.input k p
  have now := Proof.conjLeft (Control.recover ok)
  have ready := ChoiceBatch.prepare now tick choose (.refl _) funds
  have first := (Inputs.yes (giveGuard (.conjLeft (.conjLeft ready)))).eqTrans ok
  have second := (Inputs.yes (giveGuard (.conjLeft (.conjLeft (.conjLeft (.conjRight ready)))))).eqTrans first
  have call := OrdinaryCall.arm log xs ctx ann kids now tick choose site funds env
  have install := Control.installCall call
  have plan := roofPlan (k := k) (Δ := Δ) (debit (here k driver g i).board)
    (i := .zero) (fitOfGap (zeroAdd _))
  have step := Command.draw now tick (Frame.paid (Ordinary.live (.conjLeft funds))) plan
  have tail := pairStep (.conjLeft (.conjLeft (.conjRight ready))) (draw step old)
  have parts := WidthScan.cutParts fit
  have selected := Control.Waiting.firstSelection install
  exact .conjIntro second (.conjIntro install
    (.conjIntro (.conjIntro (.conjLeft selected) (.conjIntro (.conjLeft (.conjRight selected))
      ((ProofTree.packetEq _ _ _ _ _ _).eqTrans (.conjRight (.conjRight selected)))))
      (.conjIntro (.conjRight (.conjRight parts)) (.conjIntro call (atRight call (.conjLeft parts) tail)))))

def issueLaw (k : Nat) (driver : Program 3) (p i table pc F l R log w xs ctx ann kids cs : Term n) :=
  let g := SourceBudget.input k p
  let row := here k driver g i
  Formula.imp (Inputs.passes (checkCode k (compile k driver)) i g)
    (.imp (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero)))
    (.imp (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero))
    (.imp (Placement.part table pc (cutCell F ctx l R))
    (.imp (SourceBudget.funds (header g).budget row.board (cutCell F ctx l R))
    (.imp (Env.live (width k row.board) (Env.obj w))
    (.imp (WidthScan.valid (cutCell F ctx l R) (size (Env.obj w)))
    (.imp (rows k driver g i table log w ctx xs cs)
      (issued k driver g i table pc F l log w xs ctx ann kids cs R))))))))

def issueLawProof (k : Nat) (driver : Program 3) (p i table pc F l R log w xs ctx ann kids cs : Term n) :
    Proof Δ (issueLaw k driver p i table pc F l R log w xs ctx ann kids cs) := by
  unfold issueLaw
  dsimp only
  repeat apply Proof.impIntro
  exact issue ann kids (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def issueInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (issueLaw k driver
      (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7)
      (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact issueLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
