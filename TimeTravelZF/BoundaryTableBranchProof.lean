import TimeTravelZF.BoundaryTableBranch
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

def branchLawProof (k : Nat) (driver : Program 3) (p i table pc f l H log w row xs cs ann kids a b Y T R v L I J E P Q : Term n) :
    Proof Δ (branchLaw k driver p i table pc f l H log w row xs cs ann kids a b Y T R v L I J E P Q) := by
  let g := SourceBudget.input k p
  let atom := joinCode 2 a b
  let ctx := TreeScan.push atom row
  let deps := TreeScan.push (Inputs.pick row xs atom) xs
  let trees := TreeScan.push (Inputs.pick row cs atom) cs
  let right := unaryCell 1 (TreeScan.push (neg (neg f)) row) (TreeScan.push (neg (neg f)) ctx) H
  let cell := cutCell (neg f) ctx l right
  let Γ := (armed k driver g i table log (joinCode 9 atom (neg f)) Y T R w (Env.obj w) v L I J E P Q) ::
    (edgeAt k driver g i (pt w a) (pt w b)) ::
    (mem row atom) ::
    (rows k driver g i table log w row xs cs) ::
    (WidthScan.valid cell (size (Env.obj w))) ::
    (Env.live (width k (here k driver g i).board) (Env.obj w)) ::
    (SourceBudget.funds (header g).budget (here k driver g i).board cell) ::
    (Placement.part table pc cell) ::
    (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero)) ::
    (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))) ::
    (Inputs.passes (checkCode k (compile k driver)) i g) :: Δ
  repeat apply Proof.impIntro
  have ok : Proof Γ (Inputs.passes (checkCode k (compile k driver)) i g) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
  have tick : Proof Γ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
  have choose : Proof Γ (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero)) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  have site : Proof Γ (Placement.part table pc cell) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  have paid : Proof Γ (SourceBudget.funds (header g).budget (here k driver g i).board cell) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  have env : Proof Γ (Env.live (width k (here k driver g i).board) (Env.obj w)) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have fit : Proof Γ (WidthScan.valid cell (size (Env.obj w))) := (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
  have tail : Proof Γ (rows k driver g i table log w row xs cs) := (.logical (.premise (.succ (.succ (.succ .zero)))))
  have hit : Proof Γ (mem row atom) := (.logical (.premise (.succ (.succ .zero))))
  have edge : Proof Γ (edgeAt k driver g i (pt w a) (pt w b)) := (.logical (.premise (.succ .zero)))
  have outer : Proof Γ (armed k driver g i table log (joinCode 9 atom (neg f)) Y T R w (Env.obj w) v L I J E P Q) := (.logical (.premise .zero))
  have old : Proof Γ (rows k driver g i table log w ctx deps trees) :=
    Inputs.extend tail (.conjRight (.conjRight (Inputs.select tail hit)))
  have done := store ann kids ok tick choose site paid env fit old
  have now := Proof.conjLeft (Control.recover ok)
  have state := forwardCut now tick choose site paid env edge
  have issued₀ := Proof.conjLeft done
  have call := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight issued₀))))
  have pair := Proof.conjLeft (Proof.conjRight state)
  have saved := Saved.capture outer now tick (Proof.conjLeft paid) pair call
  exact .conjIntro issued₀ (.conjIntro (.conjRight done)
    (.conjIntro saved (enterKept state call fit tail)))

def branchInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (branchLaw k driver
      (.var 25) (.var 24) (.var 23) (.var 22) (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13)
      (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact branchLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
