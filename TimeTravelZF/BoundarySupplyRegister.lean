import TimeTravelZF.BoundarySupplySelection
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

def points (old : Proof Δ (running k driver g i table log book f x t r w m u l A B c C D)) :
    Proof Δ (pointsTo log (size log) f t r) := by
  have armedNow := Proof.conjRight (.conjRight (.conjRight (.conjRight old)))
  exact .conjLeft (.conjRight (.conjLeft armedNow))

def recordLaw (k : Nat) (driver : Program 3) (ledger g i table log book f x t r w m u l A B c C D pc F ctx o R W deps ann kids : Term n) :=
  let Γ := TreeScan.push (neg f) ctx
  let values := TreeScan.push x deps
  let notes₁ := TreeScan.push t ann
  let refs := TreeScan.push r kids
  let row := savedRow log F Γ notes₁ refs f x t r w m u l A B c C D
  let next := Travel.snoc book row
  let ref := reference log F Γ notes₁ refs
  let note := newNote k driver g i pc o W values
  let log₁ := extendedLog k driver g i pc F o log W values Γ notes₁ refs
  let ledger₁ := Travel.snoc ledger (Ledger.entry (Annotation.page note) Γ (Annotation.deps note) notes₁)
  Formula.imp (Links.History.consistent ledger log)
    (.imp (availableNow log ctx ann kids)
    (.imp (running k driver g i table log book f x t r w m u l A B c C D)
    (.imp (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero)))
    (.imp (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero))
    (.imp (Placement.part table pc (cutCell F Γ o R))
    (.imp (SourceBudget.funds (header g).budget (here k driver g i).board (cutCell F Γ o R))
    (.imp (Env.live (width k (here k driver g i).board) (Env.obj W))
      (.conj (afterCut k driver g i table log next pc F Γ o W values notes₁ refs)
      (.conj (Links.History.consistent ledger₁ log₁)
      (.conj (mem (Links.context ref) (neg f))
        (Travel.slot next (size book) (chosenRow note ref f w m u l A B c C D))))))))))))

def recordLawProof (k : Nat) (driver : Program 3) (ledger g i table log book f x t r w m u l A B c C D pc F ctx o R W deps ann kids : Term n) :
    Proof Δ (recordLaw k driver ledger g i table log book f x t r w m u l A B c C D pc F ctx o R W deps ann kids) := by
  unfold recordLaw
  dsimp only
  repeat apply Proof.impIntro
  exact finish
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))
where
  finish {Δ : List (Formula n)}
    (hist : Proof Δ (Links.History.consistent ledger log))
    (live : Proof Δ (availableNow log ctx ann kids))
    (old : Proof Δ (running k driver g i table log book f x t r w m u l A B c C D))
    (tick : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))))
    (choose : Proof Δ (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero)))
    (site : Proof Δ (Placement.part table pc (cutCell F (TreeScan.push (neg f) ctx) o R)))
    (funds : Proof Δ (SourceBudget.funds (header g).budget (here k driver g i).board
      (cutCell F (TreeScan.push (neg f) ctx) o R)))
    (env : Proof Δ (Env.live (width k (here k driver g i).board) (Env.obj W))) :
    let Γ := TreeScan.push (neg f) ctx
    let values := TreeScan.push x deps
    let notes₁ := TreeScan.push t ann
    let refs := TreeScan.push r kids
    let row := savedRow log F Γ notes₁ refs f x t r w m u l A B c C D
    let next := Travel.snoc book row
    let ref := reference log F Γ notes₁ refs
    let note := newNote k driver g i pc o W values
    let log₁ := extendedLog k driver g i pc F o log W values Γ notes₁ refs
    let ledger₁ := Travel.snoc ledger (Ledger.entry (Annotation.page note) Γ (Annotation.deps note) notes₁)
    Proof Δ (.conj (afterCut k driver g i table log next pc F Γ o W values notes₁ refs)
      (.conj (Links.History.consistent ledger₁ log₁)
      (.conj (mem (Links.context ref) (neg f))
        (Travel.slot next (size book) (chosenRow note ref f w m u l A B c C D))))) := by
    have ready := register live (points old)
    let note := newNote k driver g i pc o W (TreeScan.push x deps)
    have hist₁ := extend note F hist ready
    have put := attach (TreeScan.push x deps) (TreeScan.push t ann) (TreeScan.push r kids)
      old tick choose site funds env
    have match₁ := selected (Δ := Δ) (T := note) log F f ctx ann kids t r x deps w m u l A B c C D
      (payloadEq _ _ _ _ _ _ _ _ _ _ _)
    exact .conjIntro (.conjLeft put) (.conjIntro hist₁ (.conjIntro (.conjLeft match₁)
      ((Proof.conjRight put).eqTrans (mapOne .succ (Proof.conjRight match₁).symmEq))))

def recordInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (recordLaw k driver
      (.var 27) (.var 26) (.var 25) (.var 24) (.var 23) (.var 22) (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16) (.var 15) (.var 14)
      (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact recordLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
