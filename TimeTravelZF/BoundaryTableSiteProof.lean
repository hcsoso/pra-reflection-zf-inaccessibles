import TimeTravelZF.BoundaryTableSiteLaw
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

open Source.Quote (form contextP addr)
open Library.Encode (Builds ident cons raw)
variable (hi : α < depth) (service : localRoofs υ ∈ Γ) (below : Aux.F.prec α υ ∈ Γ)
  (next : Aux.Der (depth+1) nums (nextContext α υ Γ))

set_option maxHeartbeats 1200000 in
def siteLawProof {bookIndex : Nat} (path : Reach (Theory.Compile.TowerReplay.start bookIndex) bs (entrySite hi service below next))
    (driver : Program 3) (p i pc log w xs cs ann kids ann₁ kids₁ d m X : Term n) :
    Proof Δ (siteLaw hi service below next k driver p i pc log w xs cs ann kids ann₁ kids₁ d m X) := by
  let table := sourceTable k p
  let a := Term.numeral (n := n) α
  let b := Term.numeral (n := n) υ
  let f := formulaAt (n := n) α υ
  let l := code (n := n) (instanceSite α υ depth nums Γ)
  let o := code (n := n) (splitSite α υ depth nums Γ)
  let h := code (n := n) (keySite α υ depth nums Γ next.erase)
  let Z := code (n := n) (receiverSite α υ depth nums Γ)
  let U := code (n := n) (orderSite α υ depth nums Γ)
  let ctx := val (n := n) (contextP Γ)
  let cell := code (n := n) (entrySite hi service below next)
  let g := SourceBudget.input k p
  let atom := joinCode 2 a b
  let F := joinCode 9 atom (neg f)
  let row := TreeScan.push (neg F) ctx
  let bctx := TreeScan.push atom row
  let j := two i
  let pc₁ := Term.unary .succ (.binary skipLeft pc l)
  let log₁ := extendedLog k driver g i pc F l log w xs ctx ann kids
  let Y := proofValue k driver g i pc l w xs
  let T := newNote k driver g i pc l w xs
  let R := reference log F ctx ann kids
  let values := TreeScan.push Y xs
  let bdeps := TreeScan.push (Inputs.pick row values atom) values
  let tag := Control.cutPacket k driver g j pc₁ (neg f) o log₁ w bdeps bctx ann₁ kids₁
  let s := two j
  let Ξ := (Internal.lower (size (Env.obj w)) (.numeral depth)) ::
    (Internal.lower (here k driver g i).grade (required f)) ::
    (.eq (inputAt k driver g (.unary .succ (two s))) (.unary returnCode (packet T R (Env.obj w)))) ::
    (.eq (inputAt k driver g (two s)) (.unary returnCode tag)) ::
    (.eq (inputAt k driver g (.unary .succ s)) (askPair .zero)) ::
    (.eq (inputAt k driver g s) (askDraw (Permanent.roof .zero))) ::
    (.eq (inputAt k driver g (.unary .succ (two i))) (askPair .zero)) ::
    (.eq (inputAt k driver g (two i)) (askDraw (Permanent.roof .zero))) ::
    (Ledger.Physical.aligned (snapshot k (here k driver g i).log (here k driver g i).board) ctx xs cs) ::
    (rows k driver g i table log w ctx xs cs) ::
    (WidthScan.valid cell (size (Env.obj w))) ::
    (Env.live (width k (here k driver g i).board) (Env.obj w)) ::
    (SourceBudget.funds (header g).budget (here k driver g i).board cell) ::
    (Placement.part table pc cell) ::
    (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero)) ::
    (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))) ::
    (Inputs.passes (checkCode k (compile k driver)) i g) :: Δ
  repeat apply Proof.impIntro
  have eq := entryEq (Δ := Ξ) hi service below next
  have slots := entrySlots (Δ := Ξ) (w := w) hi service below next path (.logical (.premise .zero))
  have law := eightLawProof (Δ := Ξ) k driver p i table pc f l o h Z U log w ctx xs cs ann kids a b ann₁ kids₁ d m X
  have law := Proof.impElim law (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))
  have law := Proof.impElim law (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))
  have law := Proof.impElim law (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))
  have law := Proof.impElim law (movePart eq (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))
  have law := Proof.impElim law (moveFunds eq (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
  have law := Proof.impElim law (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
  have law := Proof.impElim law (WidthScan.change eq (.refl _) (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
  have law := Proof.impElim law (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
  have law := Proof.impElim law (hitOrder below)
  have law := Proof.impElim law (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  have law := Proof.impElim law (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  have law := Proof.impElim law (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  have law := Proof.impElim law (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have law := Proof.impElim law (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
  have law := Proof.impElim law (.logical (.premise (.succ (.succ (.succ .zero)))))
  have law := Proof.impElim law (.logical (.premise (.succ (.succ .zero))))
  have law := Proof.impElim law (.logical (.premise (.succ .zero)))
  have law := Proof.impElim law (.conjLeft slots)
  have law := Proof.impElim law (.conjRight slots)
  exact law

def siteInPRA (path : Reach (Theory.Compile.TowerReplay.start k) bs (entrySite hi service below next)) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (siteLaw hi service below next k driver
      (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7)
      (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact siteLawProof hi service below next path driver _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
