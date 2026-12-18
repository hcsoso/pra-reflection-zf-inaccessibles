import TimeTravelZF.BoundarySupplyFollow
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


def afterCut (k : Nat) (driver : Program 3)
    (g i table log book pc F ctx o W deps ann kids : Term n) :=
  let j := Term.unary .succ i
  let next := Term.unary .succ j
  let N := (header g).budget
  let now := here k driver g j
  let b := debit now.board
  let x := Series.handle k N now.log b .zero 0
  let z := Series.handle k N now.log b .zero 1
  let u := ChoiceBatch.savedAt k driver g j .zero
  let nextLog := extendedLog k driver g i pc F o log W deps ctx ann kids
  let note := newNote k driver g i pc o W deps
  running k driver g next table nextLog book F (Travel.denial x z (dest o pc W) deps)
    note (reference log F ctx ann kids) W (Env.obj W) u .zero
    (time k N now.log b .zero 0) (time k N now.log b .zero 1) N (indices x) (indices z)

def savedRow (log F ctx ann kids f x t r w m u l A B c C D : Term n) :=
  datum (Links.number (reference log F ctx ann kids)) f x t r w m u l A B c C D

def attach (deps ann kids : Term n)
    (old : Proof Δ (running k driver g i table log book f x t r w m u l A B c C D))
    (tick : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))))
    (choose : Proof Δ (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero)))
    (site : Proof Δ (Placement.part table pc (cutCell F ctx o R)))
    (funds : Proof Δ (SourceBudget.funds (header g).budget (here k driver g i).board
      (cutCell F ctx o R)))
    (env : Proof Δ (Env.live (width k (here k driver g i).board) (Env.obj W))) :
    let row := savedRow log F ctx ann kids f x t r w m u l A B c C D
    let next := Travel.snoc book row
    Proof Δ (.conj (afterCut k driver g i table log next pc F ctx o W deps ann kids)
      (Travel.slot next (size book) row)) := by
  have data := Proof.conjRight (.conjRight old)
  have now := Proof.conjLeft (.conjRight old)
  have child := Proof.conjRight (.conjRight data)
  have done := ChoiceBatch.prepare now tick choose (.refl _) funds
  have reg := Proof.conjLeft (.conjRight done)
  have step := Proof.conjLeft reg
  have pass := ChoiceBatch.extend (.conjLeft old) done
  have parent := arm log deps ctx ann kids now tick choose site funds env
  have kept := capture child now tick (.conjLeft funds) step parent
  have grown := through pass (withinNext (withinNext (withinSelf i))) (Proof.conjLeft data)
  have all := add (extendLog _ grown) (.conjIntro (.conjLeft (.conjRight data)) kept)
  exact .conjIntro (.conjIntro pass (.conjIntro (.conjLeft (.conjRight step))
    (.conjIntro all (.conjIntro (nextTime _ _ _ _ _ 0) parent)))) (Travel.Birth.last _ _)

def attachLaw (k : Nat) (driver : Program 3) (g i table log book f x t r w m u l A B c C D pc F ctx o R W deps ann kids : Term n) :=
  let row := savedRow log F ctx ann kids f x t r w m u l A B c C D
  let next := Travel.snoc book row
  Formula.imp (running k driver g i table log book f x t r w m u l A B c C D)
    (.imp (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero)))
    (.imp (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero))
    (.imp (Placement.part table pc (cutCell F ctx o R))
    (.imp (SourceBudget.funds (header g).budget (here k driver g i).board (cutCell F ctx o R))
    (.imp (Env.live (width k (here k driver g i).board) (Env.obj W))
      (.conj (afterCut k driver g i table log next pc F ctx o W deps ann kids)
        (Travel.slot next (size book) row)))))))

def attachLawProof (k : Nat) (driver : Program 3) (g i table log book f x t r w m u l A B c C D pc F ctx o R W deps ann kids : Term n) :
    Proof Δ (attachLaw k driver g i table log book f x t r w m u l A B c C D pc F ctx o R W deps ann kids) := by
  unfold attachLaw
  dsimp only
  repeat apply Proof.impIntro
  exact attach (R := R) deps ann kids
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def attachInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (attachLaw k driver
      (.var 26) (.var 25) (.var 24) (.var 23) (.var 22) (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13)
      (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact attachLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
