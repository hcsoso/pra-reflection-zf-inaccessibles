import TimeTravelZF.BoundarySupplyStageCollect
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

def result (k : Nat) (driver : Program 3) (ledger dir g i table log book ctx deps ann kids slots pc F o W : Term n) :=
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
  let ledger₁ := Travel.snoc ledger (Ledger.entry (Annotation.page note) ctx (Annotation.deps note) ann)
  state k driver ledger₁ (Travel.snoc dir slots) g next table nextLog book F (Travel.denial x z (dest o pc W) deps)
    note (reference log F ctx ann kids) W (Env.obj W) u .zero
    (time k N now.log b .zero 0) (time k N now.log b .zero 1) N (indices x) (indices z)


/-- The physical cut is performed once. All new obligations name its
actual page, while earlier rows retain their original archive entries. -/
def cut (all : Proof Δ (ready k driver ledger dir g i table log book ctx deps ann kids slots))
    (tick : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))))
    (choose : Proof Δ (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero)))
    (site : Proof Δ (Placement.part table pc (cutCell F ctx o R)))
    (funds : Proof Δ (SourceBudget.funds (header g).budget (here k driver g i).board (cutCell F ctx o R)))
    (env : Proof Δ (Env.live (width k (here k driver g i).board) (Env.obj W))) :
    Proof Δ (result k driver ledger dir g i table log book ctx deps ann kids slots pc F o W) := by
  have now := Proof.conjRight all
  have hist := Proof.conjRight now
  have rows := Proof.conjRight hist
  have list := Proof.conjRight rows
  have context := Proof.conjRight list
  have done := ChoiceBatch.prepare (.conjLeft now) tick choose (.refl _) funds
  have step := Proof.conjLeft (.conjLeft (.conjRight done))
  have pass := ChoiceBatch.extend (.conjLeft all) done
  have parent := arm log deps ctx ann kids (.conjLeft now) tick choose site funds env
  have event₁ : Proof Δ (event k driver g i table log pc F ctx o W deps ann kids R) :=
    .conjIntro pass (.conjIntro (.conjLeft now) (.conjIntro tick
      (.conjIntro (.conjLeft funds) (.conjIntro step parent))))
  let note := newNote k driver g i pc o W deps
  have next := Scope.extend note F (.conjLeft hist) (.conjLeft context)
  have full := sealContext (T := note) F (payloadEq _ _ _ _ _ _ _ _ _ _ _) (.conjRight context)
  have dir₁ := store (.conjLeft rows) full
  exact .conjIntro next (.conjIntro dir₁ (.conjIntro pass
    (.conjIntro (.conjLeft (.conjRight step)) (.conjIntro (freezeAll event₁ (.conjLeft list))
      (.conjIntro (nextTime _ _ _ _ _ 0) parent)))))

def cutLaw (k : Nat) (driver : Program 3) (ledger dir g i table log book ctx deps ann kids slots pc F o R W : Term n) :=
  Formula.imp (ready k driver ledger dir g i table log book ctx deps ann kids slots)
    (.imp (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero)))
    (.imp (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero))
    (.imp (Placement.part table pc (cutCell F ctx o R))
    (.imp (SourceBudget.funds (header g).budget (here k driver g i).board (cutCell F ctx o R))
    (.imp (Env.live (width k (here k driver g i).board) (Env.obj W))
      (result k driver ledger dir g i table log book ctx deps ann kids slots pc F o W))))))

def cutLawProof (k : Nat) (driver : Program 3) (ledger dir g i table log book ctx deps ann kids slots pc F o R W : Term n) :
    Proof Δ (cutLaw k driver ledger dir g i table log book ctx deps ann kids slots pc F o R W) := by
  unfold cutLaw
  repeat apply Proof.impIntro
  exact cut (ledger := ledger) (dir := dir) (g := g) (i := i) (table := table) (log := log) (book := book) (ctx := ctx) (deps := deps) (ann := ann) (kids := kids) (slots := slots) (pc := pc) (F := F) (o := o) (R := R) (W := W)
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def cutInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (cutLaw k driver
      (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8)
      (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact cutLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _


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
