import TimeTravelZF.BoundarySupplyCost
import TimeTravelZF.BoundaryChoiceCut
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

variable {table : Term n}

def atCut (k : Nat) (driver : Program 3) (g i table pc f l r : Term n) :=
  let next := Term.unary .succ i
  let now := here k driver g next
  let last := here k driver g (.unary .succ next)
  stored k (header g).budget table pc f l r now.log (debit now.board) .zero last.log last.board 0

def fromPrepared (site : Proof Δ (Placement.part table pc (cutCell f ctx l r)))
    (done : Proof Δ (ChoiceBatch.prepared k driver g i f l r)) :
    Proof Δ (atCut k driver g i table pc f l r) := by
  have reg := Proof.conjLeft (.conjRight done)
  have bounds := Proof.conjRight (.conjRight done)
  have paid := Proof.conjRight bounds
  exact storePair site (.conjLeft (.conjRight reg)) (.conjLeft bounds)
    (.conjLeft paid) (.conjRight paid)

def sourceTable (k : Nat) (p : Term n) := Reindex.compiledTable (SourceBudget.program k) p

def transition (k : Nat) (driver : Program 3) (p i pc f ctx l r : Term n) :=
  let g := SourceBudget.input k p
  let policy := compile k driver
  let table := sourceTable k p
  let x := cutCell f ctx l r
  let test := Inputs.passes (n := n) (checkCode k policy)
  Formula.imp (test i g)
    (.imp (current k policy g i)
    (.imp (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero)))
    (.imp (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero))
    (.imp (Placement.part table pc x)
    (.imp (SourceBudget.funds (header g).budget (here k driver g i).board x)
      (.conj (test (.unary .succ (.unary .succ i)) g) (atCut k driver g i table pc f l r)))))))

def transitionProof (k : Nat) (driver : Program 3) (p i pc f ctx l r : Term n) :
    Proof Δ (transition k driver p i pc f ctx l r) := by
  unfold transition
  dsimp only
  repeat apply Proof.impIntro
  apply Proof.conjIntro
  · apply ChoiceBatch.extend (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (f := f) (l := l) (r := r)
    exact ChoiceBatch.prepare (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
      (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise (.succ (.succ .zero))))
      (.refl (cutCell f ctx l r)) (.logical (.premise .zero))
  · apply fromPrepared (ctx := ctx) (.logical (.premise (.succ .zero)))
    exact ChoiceBatch.prepare (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
      (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise (.succ (.succ .zero))))
      (.refl (cutCell f ctx l r)) (.logical (.premise .zero))

def transitionInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all
      (transition k driver (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))) := by
  repeat apply Proof.allIntro
  exact transitionProof _ _ _ _ _ _ _ _ _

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
