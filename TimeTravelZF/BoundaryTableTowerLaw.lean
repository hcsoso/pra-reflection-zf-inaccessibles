import TimeTravelZF.BoundaryTableTowerFrame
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

namespace Fixed
open Aux.Boundary (powerContext)
open Source.Quote (contextP)

def levelLaw {k j : Nat} (hj : j ≤ k) (init : Program 1) (step rest : Program 3) (p i pc log xs cs ann kids ann₁ kids₁ d m z x y : Term n) :=
  let w := towerReceiver k j x y
  let bs := route k j
  let depth := j
  let nums := 0
  let Γ := powerFrameAt k j
  let r₀ := (frameFacts hj).1
  let hr := (frameFacts hj).2.1
  let bookIndex := k
  let k := k+1
  let next := afterPower depth nums r₀
  let Γ := powerContext Γ
  let α := 0
  let υ := 2
  let depth := depth+3
  let driver := Queue.driverCode init step rest
  let table := sourceTable k p
  let f := formulaAt (n := n) α υ
  let l := code (n := n) (instanceSite α υ depth nums Γ)
  let o := code (n := n) (splitSite α υ depth nums Γ)
  let ctx := val (n := n) (contextP Γ)
  let cell := code (n := n) (entrySite (Nat.succ_pos _) (upper hr) (lower _) next)
  let g := SourceBudget.input k p
  Formula.imp (Inputs.passes (checkCode k (compile k driver)) i g)
    (.imp (Placement.part table pc cell)
    (.imp (SourceBudget.funds (header g).budget (here k driver g i).board cell)
    (.imp (Internal.lower (width k (here k driver g i).board) (.unary .succ x))
    (.imp (Internal.lower (width k (here k driver g i).board) (.unary .succ y))
    (.imp (rows k driver g i table log w ctx xs cs)
    (.imp (Ledger.Physical.aligned (snapshot k (here k driver g i).log (here k driver g i).board) ctx xs cs)
    (.imp (Internal.lower (here k driver g i).grade .one)
    (.imp (.eq (Queue.event init step g i)
      (.ternary (Queue.loadCode k) (Theory.Compile.TowerReplay.point bookIndex (bs ++ powerPath))
        (width k (here k driver g i).board) (pair (Env.obj w) z)))
      (.conj (.eq (Queue.event init step g (two (two (two (two (two i)))))) z)
       (.conj (Inputs.passes (checkCode k (compile k driver)) (two (two (two (two (two i))))) g)
        (.conj (.conj (childState k depth driver g i (neg f) w)
            (.eq (here k driver g (two (two (two (two (two i)))))).grade .one))
          (.conj (costBetween 6 (here k driver g i).board
            (here k driver g (two (two (two (two (two i)))))).board)
            (.conj (.eq (endpoint k (here k driver g (two (two (two (two (two i)))))).board)
              (pointAtReturn k driver g i))
              (childResult k α υ depth nums Γ next.erase driver p i table pc l o log w xs cs ann kids ann₁ kids₁ d m))))))))))))))

set_option maxHeartbeats 1600000 in
def levelLawProof {k j : Nat} (hj : j ≤ k) (init : Program 1) (step rest : Program 3) (p i pc log xs cs ann kids ann₁ kids₁ d m z x y : Term n) :
    Proof Δ (levelLaw hj init step rest p i pc log xs cs ann kids ann₁ kids₁ d m z x y) := by
  let w := towerReceiver k j x y
  let bs := route k j
  let depth := j
  let nums := 0
  let Γ := powerFrameAt k j
  let r₀ := (frameFacts hj).1
  let hr := (frameFacts hj).2.1
  let bookIndex := k
  let k := k+1
  let next := afterPower depth nums r₀
  let Γ := powerContext Γ
  let α := 0
  let υ := 2
  let depth := depth+3
  let driver := Queue.driverCode init step rest
  let table := sourceTable k p
  let f := formulaAt (n := n) α υ
  let l := code (n := n) (instanceSite α υ depth nums Γ)
  let o := code (n := n) (splitSite α υ depth nums Γ)
  let ctx := val (n := n) (contextP Γ)
  let cell := code (n := n) (entrySite (Nat.succ_pos _) (upper hr) (lower _) next)
  let g := SourceBudget.input k p
  let Ξ := ((.eq (Queue.event init step g i)
      (.ternary (Queue.loadCode k) (Theory.Compile.TowerReplay.point bookIndex (bs ++ powerPath))
        (width k (here k driver g i).board) (pair (Env.obj w) z)))) ::
    ((Internal.lower (here k driver g i).grade .one)) ::
    ((Ledger.Physical.aligned (snapshot k (here k driver g i).log (here k driver g i).board) ctx xs cs)) ::
    ((rows k driver g i table log w ctx xs cs)) ::
    ((Internal.lower (width k (here k driver g i).board) (.unary .succ y))) ::
    ((Internal.lower (width k (here k driver g i).board) (.unary .succ x))) ::
    ((SourceBudget.funds (header g).budget (here k driver g i).board cell)) ::
    ((Placement.part table pc cell)) ::
    ((Inputs.passes (checkCode k (compile k driver)) i g)) :: Δ
  repeat apply Proof.impIntro
  have h0 : Proof Ξ (Inputs.passes (checkCode k (compile k driver)) i g) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  have h1 : Proof Ξ (Placement.part table pc cell) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  have h2 : Proof Ξ (SourceBudget.funds (header g).budget (here k driver g i).board cell) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  have h3 : Proof Ξ (Internal.lower (width k (here k driver g i).board) (.unary .succ x)) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have h4 : Proof Ξ (Internal.lower (width k (here k driver g i).board) (.unary .succ y)) := (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
  have h5 : Proof Ξ (rows k driver g i table log w ctx xs cs) := (.logical (.premise (.succ (.succ (.succ .zero)))))
  have h6 : Proof Ξ (Ledger.Physical.aligned (snapshot k (here k driver g i).log (here k driver g i).board) ctx xs cs) := (.logical (.premise (.succ (.succ .zero))))
  have h7 : Proof Ξ (Internal.lower (here k driver g i).grade .one) := (.logical (.premise (.succ .zero)))
  have h8 : Proof Ξ (.eq (Queue.event init step g i)
      (.ternary (Queue.loadCode k) (Theory.Compile.TowerReplay.point bookIndex (bs ++ powerPath))
        (width k (here k driver g i).board) (pair (Env.obj w) z))) := (.logical (.premise .zero))
  have room : Proof Ξ (Internal.lower (size (Env.obj w)) (.numeral depth)) :=
    replaceBound (receiverLength bookIndex j x y).symmEq (.refl _) (withinSelf _)
  have wide := Proof.conjRight (Theory.Compile.TowerReplay.atDepth (serviceAt hj) room)
  have law := stableLawProof (Δ := Ξ) (k := k) (Nat.succ_pos _) (upper hr)
    (lower _) next (serviceAt hj) init step rest p i pc log w xs cs ann kids ann₁ kids₁ d m z
  have law := Proof.impElim law h0
  have law := Proof.impElim law h1
  have law := Proof.impElim law h2
  have law := Proof.impElim law (receiverLive j h3 h4)
  have law := Proof.impElim law wide
  have law := Proof.impElim law h5
  have law := Proof.impElim law h6
  have law := Proof.impElim law h7
  have law := Proof.impElim law room
  have law := Proof.impElim law (inSlot (receiverName bookIndex j x y))
  exact Proof.impElim law h8

def canonicalInPRA {k j : Nat} (hj : j ≤ k) (init : Program 1) (step rest : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (levelLaw hj init step rest
      (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7)
      (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact levelLawProof hj init step rest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Fixed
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
