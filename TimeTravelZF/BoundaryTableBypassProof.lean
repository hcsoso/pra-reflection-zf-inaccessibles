import TimeTravelZF.BoundaryTableBypass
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

def bypassLawProof (k : Nat) (driver : Program 3) (p i table pc f l o H log w ctx xs cs ann kids a b : Term n) :
    Proof Δ (bypassLaw k driver p i table pc f l o H log w ctx xs cs ann kids a b) := by
  let g := SourceBudget.input k p
  let atom := joinCode 2 a b
  let F := joinCode 9 atom (neg f)
  let row := TreeScan.push (neg F) ctx
  let right := cutCell atom row o H
  let cell := cutCell F ctx l right
  let Γ := (Ledger.Physical.aligned (snapshot k (here k driver g i).log (here k driver g i).board) ctx xs cs) ::
    (mem ctx atom) ::
    (rows k driver g i table log w ctx xs cs) ::
    (WidthScan.valid cell (size (Env.obj w))) ::
    (Env.live (width k (here k driver g i).board) (Env.obj w)) ::
    (SourceBudget.funds (header g).budget (here k driver g i).board cell) ::
    (Placement.part table pc cell) ::
    (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero)) ::
    (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))) ::
    (Inputs.passes (checkCode k (compile k driver)) i g) :: Δ
  repeat apply Proof.impIntro
  have ok : Proof Γ (Inputs.passes (checkCode k (compile k driver)) i g) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
  have tick : Proof Γ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  have choose : Proof Γ (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero)) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  have site : Proof Γ (Placement.part table pc cell) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  have paid : Proof Γ (SourceBudget.funds (header g).budget (here k driver g i).board cell) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have env : Proof Γ (Env.live (width k (here k driver g i).board) (Env.obj w)) := (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
  have fit : Proof Γ (WidthScan.valid cell (size (Env.obj w))) := (.logical (.premise (.succ (.succ (.succ .zero)))))
  have old : Proof Γ (rows k driver g i table log w ctx xs cs) := (.logical (.premise (.succ (.succ .zero))))
  have hit : Proof Γ (mem ctx atom) := (.logical (.premise (.succ .zero)))
  have physical : Proof Γ (Ledger.Physical.aligned (snapshot k (here k driver g i).log (here k driver g i).board) ctx xs cs) := (.logical (.premise .zero))
  have edge := lookupOrder old physical hit
  have done := store ann kids ok tick choose site paid env fit old
  have state := forwardCut (.conjLeft (Control.recover ok)) tick choose site paid env edge
  have rightData := Proof.conjRight (Proof.conjRight state)
  have leftSite := (Placement.cut (Proof.conjLeft rightData)).left
  have money := Proof.conjLeft (Proof.conjRight rightData)
  have smaller := Proof.conjLeft (Proof.conjRight (SourceBudget.cutBounds (.refl _) (Proof.conjRight money)))
  have valid := Proof.conjRight (Proof.conjRight (WidthScan.cutParts fit))
  have leftWidth := Proof.conjLeft (Proof.conjRight (WidthScan.cutParts valid))
  have data := Proof.conjRight (Proof.conjRight rightData)
  exact .conjIntro (.conjLeft done) (.conjIntro (.conjRight done)
    (.conjIntro leftSite (.conjIntro (SourceBudget.savedChild money smaller (.refl _))
    (.conjIntro leftWidth (.conjIntro (.conjLeft data) (.conjIntro (.conjLeft (.conjRight data))
    (.conjIntro (Travel.memTail _ hit) (.conjLeft (.conjRight (.conjRight data))))))))))

def bypassInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (bypassLaw k driver
      (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8)
      (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact bypassLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
