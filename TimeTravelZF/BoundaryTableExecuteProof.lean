import TimeTravelZF.BoundaryTableExecute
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
def executeLawProof {bookIndex : Nat} (path : Reach (Theory.Compile.TowerReplay.start bookIndex) bs (entrySite hi service below next))
    (init : Program 1) (step rest : Program 3) (p i pc log w xs cs ann kids ann₁ kids₁ d m X z : Term n) :
    Proof Δ (executeLaw hi service below next k init step rest p i pc log w xs cs ann kids ann₁ kids₁ d m X z) := by
  let driver := Queue.driverCode init step rest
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
  let Ξ := (.eq (Queue.event init step g i)
      (.ternary Queue.blockCode (width k (here k driver g i).board) (required f) z)) ::
    (Internal.lower (size (Env.obj w)) (.numeral depth)) ::
    (Internal.lower (here k driver g i).grade (required f)) ::
    (Ledger.Physical.aligned (snapshot k (here k driver g i).log (here k driver g i).board) ctx xs cs) ::
    (rows k driver g i table log w ctx xs cs) ::
    (WidthScan.valid cell (size (Env.obj w))) ::
    (Env.live (width k (here k driver g i).board) (Env.obj w)) ::
    (SourceBudget.funds (header g).budget (here k driver g i).board cell) ::
    (Placement.part table pc cell) ::
    (Inputs.passes (checkCode k (compile k driver)) i g) :: Δ
  repeat apply Proof.impIntro
  have ok : Proof Ξ (Inputs.passes (checkCode k (compile k driver)) i g) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
  have site : Proof Ξ (Placement.part table pc cell) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  have paid : Proof Ξ (SourceBudget.funds (header g).budget (here k driver g i).board cell) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  have env : Proof Ξ (Env.live (width k (here k driver g i).board) (Env.obj w)) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  have fit : Proof Ξ (WidthScan.valid cell (size (Env.obj w))) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have old : Proof Ξ (rows k driver g i table log w ctx xs cs) := (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
  have physical : Proof Ξ (Ledger.Physical.aligned (snapshot k (here k driver g i).log (here k driver g i).board) ctx xs cs) := (.logical (.premise (.succ (.succ (.succ .zero)))))
  have grade : Proof Ξ (Internal.lower (here k driver g i).grade (required f)) := (.logical (.premise (.succ (.succ .zero))))
  have room : Proof Ξ (Internal.lower (size (Env.obj w)) (.numeral depth)) := (.logical (.premise (.succ .zero)))
  have pending : Proof Ξ (.eq (Queue.event init step g i)
      (.ternary Queue.blockCode (width k (here k driver g i).board) (required f) z)) := (.logical (.premise .zero))
  have execution := Queue.play k rest pending
  have parts := Proof.conjLeft execution
  have cmd0 := Proof.conjLeft parts
  have parts := Proof.conjRight parts
  have cmd1 := Proof.conjLeft parts
  have parts := Proof.conjRight parts
  have cmd2 := Proof.conjLeft parts
  have parts := Proof.conjRight parts
  have cmd3 := Proof.conjLeft parts
  have parts := Proof.conjRight parts
  have cmd4 := Proof.conjLeft parts
  have parts := Proof.conjRight parts
  have cmd5 := Proof.conjLeft parts
  have parts := Proof.conjRight parts
  have cmd6 := Proof.conjLeft parts
  have parts := Proof.conjRight parts
  have cmd7 := parts
  have data := moveFunds (entryEq hi service below next) paid
  have calls := returnOffsets (f := f) (l := l) (o := o) (h := h) (Z := Z) (U := U)
    (ctx := ctx) (a := a) (b := b) pc log w xs ann kids ann₁ kids₁
    (Proof.conjLeft (Control.recover ok)) cmd0 cmd1 cmd2 data
  have law := siteLawProof (k := k) (Δ := Ξ) hi service below next path driver p i pc log w xs cs ann kids ann₁ kids₁ d m X
  have law := Proof.impElim law ok
  have law := Proof.impElim law cmd0
  have law := Proof.impElim law cmd1
  have law := Proof.impElim law site
  have law := Proof.impElim law paid
  have law := Proof.impElim law env
  have law := Proof.impElim law fit
  have law := Proof.impElim law old
  have law := Proof.impElim law physical
  have law := Proof.impElim law cmd2
  have law := Proof.impElim law cmd3
  have law := Proof.impElim law cmd4
  have law := Proof.impElim law cmd5
  have law := Proof.impElim law (cmd6.eqTrans (Proof.conjLeft calls).symmEq)
  have law := Proof.impElim law (cmd7.eqTrans (Proof.conjRight calls).symmEq)
  have law := Proof.impElim law grade
  have law := Proof.impElim law room
  exact .conjIntro (.conjRight execution) law

def executeInPRA (path : Reach (Theory.Compile.TowerReplay.start k) bs (entrySite hi service below next))
    (init : Program 1) (step rest : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (executeLaw hi service below next k init step rest
      (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7)
      (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact executeLawProof hi service below next path init step rest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
