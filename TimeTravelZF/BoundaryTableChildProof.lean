import TimeTravelZF.BoundaryTableChildState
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


def childLaw (k : Nat) (init : Program 1) (step rest : Program 3) (p i pc log w xs cs ann kids ann₁ kids₁ d m z : Term n) :=
  let driver := Queue.driverCode init step rest
  let table := sourceTable k p
  let b := Term.numeral (n := n) υ
  let f := formulaAt (n := n) α υ
  let l := code (n := n) (instanceSite α υ depth nums Γ)
  let o := code (n := n) (splitSite α υ depth nums Γ)
  let ctx := val (n := n) (contextP Γ)
  let cell := code (n := n) (entrySite hi service below next)
  let g := SourceBudget.input k p
  Formula.imp (Inputs.passes (checkCode k (compile k driver)) i g)
    (.imp (Placement.part table pc cell)
    (.imp (SourceBudget.funds (header g).budget (here k driver g i).board cell)
    (.imp (Env.live (width k (here k driver g i).board) (Env.obj w))
    (.imp (WidthScan.valid cell (size (Env.obj w)))
    (.imp (rows k driver g i table log w ctx xs cs)
    (.imp (Ledger.Physical.aligned (snapshot k (here k driver g i).log (here k driver g i).board) ctx xs cs)
    (.imp (Internal.lower (here k driver g i).grade (required f))
    (.imp (Internal.lower (size (Env.obj w)) (.numeral depth))
    (.imp (slotBound k (pt w b))
    (.imp (.eq (Queue.event init step g i)
      (.ternary (Queue.tenCode k) (width k (here k driver g i).board) f (pair (pt w b) z)))
      (.conj (.eq (Queue.event init step g (two (two (two (two (two i)))))) z)
       (.conj (Inputs.passes (checkCode k (compile k driver)) (two (two (two (two (two i))))) g)
        (.conj (childState k depth driver g i f w)
          (childResult k α υ depth nums Γ next.erase driver p i table pc l o log w xs cs ann kids ann₁ kids₁ d m))))))))))))))

set_option maxHeartbeats 1500000 in
def childLawProof (path : Reach (Theory.Compile.TowerReplay.start k) bs (entrySite hi service below next))
    (init : Program 1) (step rest : Program 3) (p i pc log w xs cs ann kids ann₁ kids₁ d m z : Term n) :
    Proof Δ (childLaw hi service below next k init step rest p i pc log w xs cs ann kids ann₁ kids₁ d m z) := by
  let driver := Queue.driverCode init step rest
  let table := sourceTable k p
  let b := Term.numeral (n := n) υ
  let f := formulaAt (n := n) α υ
  let l := code (n := n) (instanceSite α υ depth nums Γ)
  let o := code (n := n) (splitSite α υ depth nums Γ)
  let h := code (n := n) (keySite α υ depth nums Γ next.erase)
  let ctx := val (n := n) (contextP Γ)
  let cell := code (n := n) (entrySite hi service below next)
  let g := SourceBudget.input k p
  let Ξ := (.eq (Queue.event init step g i)
      (.ternary (Queue.tenCode k) (width k (here k driver g i).board) f (pair (pt w b) z))) ::
    (slotBound k (pt w b)) ::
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
  have ok : Proof Ξ (Inputs.passes (checkCode k (compile k driver)) i g) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
  have site : Proof Ξ (Placement.part table pc cell) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
  have paid : Proof Ξ (SourceBudget.funds (header g).budget (here k driver g i).board cell) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  have env : Proof Ξ (Env.live (width k (here k driver g i).board) (Env.obj w)) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  have fit : Proof Ξ (WidthScan.valid cell (size (Env.obj w))) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  have old : Proof Ξ (rows k driver g i table log w ctx xs cs) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have physical : Proof Ξ (Ledger.Physical.aligned (snapshot k (here k driver g i).log (here k driver g i).board) ctx xs cs) := (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
  have grade : Proof Ξ (Internal.lower (here k driver g i).grade (required f)) := (.logical (.premise (.succ (.succ (.succ .zero)))))
  have room : Proof Ξ (Internal.lower (size (Env.obj w)) (.numeral depth)) := (.logical (.premise (.succ (.succ .zero))))
  have slot : Proof Ξ (slotBound k (pt w b)) := (.logical (.premise (.succ .zero)))
  have pending : Proof Ξ (.eq (Queue.event init step g i)
      (.ternary (Queue.tenCode k) (width k (here k driver g i).board) f (pair (pt w b) z))) := (.logical (.premise .zero))
  let a := Term.numeral (n := n) α
  let Z := code (n := n) (receiverSite α υ depth nums Γ)
  let U := code (n := n) (orderSite α υ depth nums Γ)
  let width₀ := width k (here k driver g i).board
  have start := pending.eqTrans (Queue.tenEq k width₀ f (pt w b) z)
  have exec := Queue.play k rest start
  have script := Proof.conjLeft exec
  have pair₃ := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight script)))
  have law := tenLawProof (Δ := Ξ) hi service below next path init step rest
    p i pc log w xs cs ann kids ann₁ kids₁ d m .zero z
  have law := Proof.impElim law ok
  have law := Proof.impElim law site
  have law := Proof.impElim law paid
  have law := Proof.impElim law env
  have law := Proof.impElim law fit
  have law := Proof.impElim law old
  have law := Proof.impElim law physical
  have law := Proof.impElim law grade
  have law := Proof.impElim law room
  have law := Proof.impElim law slot
  have law := Proof.impElim law pending
  have facts := Proof.conjRight (Proof.conjRight law)
  have result := Proof.conjLeft facts
  have state := Proof.conjRight facts
  have slots := entrySlots (Δ := Ξ) (w := w) hi service below next path room
  have data := witnessAtSite state result (.conjLeft slots) (.conjRight slots) slot
    (Queue.emit k rest (.conjRight exec))
  have tail := restoreFork state result (.conjLeft pair₃) (.conjLeft (.conjRight pair₃))
  have base := Retention.thirdPage (f := f) (l := l) (o := o) (h := h) (Z := Z) (U := U)
    (ctx := ctx) (a := a) (b := b) (.conjLeft (Control.recover ok)) script
    (moveFunds (entryEq hi service below next) paid) (.conjIntro old physical) result
  have aligned := alignService Γ (joinAnswer Γ tail data) base
  have live := returnedState state result data room (.conjLeft pair₃)
  exact .conjIntro (.conjLeft law) (.conjIntro (.conjLeft (.conjRight law))
    (.conjIntro live (descendService α υ depth nums Γ next.erase aligned)))

def childInPRA (path : Reach (Theory.Compile.TowerReplay.start k) bs (entrySite hi service below next))
    (init : Program 1) (step rest : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (childLaw hi service below next k init step rest
      (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7)
      (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact childLawProof hi service below next path init step rest _ _ _ _ _ _ _ _ _ _ _ _ _ _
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
