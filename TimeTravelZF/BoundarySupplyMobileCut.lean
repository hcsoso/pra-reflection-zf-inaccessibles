import TimeTravelZF.BoundarySupplyMobileList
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

def keepRow (happened : Proof Δ (event k driver g i table log pc F ctx o W deps ann kids R))
    (old : Proof Δ (Entries.valid (test k driver)
      (Dependencies.context (pair g bound) i table log) row)) :
    Proof Δ (Entries.valid (test k driver) (Dependencies.context (pair g bound)
      (.unary .succ (.unary .succ i)) table (extendedLog k driver g i pc F o log W deps ctx ann kids)) row) := by
  have e := unpair (Δ := Δ) row
  have data := decode ((mapTwo (test k driver) e (.refl _)).eqTrans old)
  have now := Proof.conjRight happened
  have tick := Proof.conjRight now
  have funds := Proof.conjRight tick
  have step := Proof.conjRight funds
  have link := Proof.conjRight data
  have active := retain (.conjRight link) (.conjLeft now) (.conjLeft tick) (.conjLeft funds)
  have next := retainPair active (.conjLeft step)
  exact (mapTwo (test k driver) e.symmEq (.refl _)).eqTrans
    (encode (.conjIntro (.conjLeft data) (.conjIntro (.conjLeft link) (retainLog _ next))))

def keep (happened : Proof Δ (event k driver g i table log pc F ctx o W deps ann kids R))
    (old : Proof Δ (live k driver g i table log bound pool)) : Proof Δ (live k driver g (.unary .succ (.unary .succ i)) table
      (extendedLog k driver g i pc F o log W deps ctx ann kids) bound pool) :=
  Entries.build (.impIntro (keepRow (PRA.under _ happened)
    (Entries.get (PRA.under _ old) (Inputs.available assumeEq))))

def crossCut (old : Proof Δ (live k driver g i table log bound pool))
    (all : Proof Δ (ready k driver ledger dir g i table log book ctx deps ann kids slots))
    (tick : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))))
    (choose : Proof Δ (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero)))
    (site : Proof Δ (Placement.part table pc (cutCell F ctx o R)))
    (funds : Proof Δ (SourceBudget.funds (header g).budget (here k driver g i).board (cutCell F ctx o R)))
    (env : Proof Δ (Env.live (width k (here k driver g i).board) (Env.obj W))) :
    Proof Δ (.conj (Stage.result k driver ledger dir g i table log book ctx deps ann kids slots pc F o W)
      (live k driver g (.unary .succ (.unary .succ i)) table
      (extendedLog k driver g i pc F o log W deps ctx ann kids) bound pool)) := by
  have now := Proof.conjLeft (.conjRight all)
  have done := ChoiceBatch.prepare now tick choose (.refl _) funds
  have step := Proof.conjLeft (.conjLeft (.conjRight done))
  have pass := ChoiceBatch.extend (.conjLeft all) done
  have parent := arm log deps ctx ann kids now tick choose site funds env
  have event₁ : Proof Δ (event k driver g i table log pc F ctx o W deps ann kids R) :=
    .conjIntro pass (.conjIntro now (.conjIntro tick (.conjIntro (.conjLeft funds) (.conjIntro step parent))))
  exact .conjIntro (Stage.cut all tick choose site funds env) (keep event₁ old)

def crossCutLaw (k : Nat) (driver : Program 3) (ledger dir g i table log book ctx deps ann kids slots pc F o R W bound pool : Term n) :=
  Formula.imp (live k driver g i table log bound pool)
    (.imp (ready k driver ledger dir g i table log book ctx deps ann kids slots)
    (.imp (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero)))
    (.imp (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero))
    (.imp (Placement.part table pc (cutCell F ctx o R))
    (.imp (SourceBudget.funds (header g).budget (here k driver g i).board (cutCell F ctx o R))
    (.imp (Env.live (width k (here k driver g i).board) (Env.obj W))
      (.conj (Stage.result k driver ledger dir g i table log book ctx deps ann kids slots pc F o W)
      (live k driver g (.unary .succ (.unary .succ i)) table
      (extendedLog k driver g i pc F o log W deps ctx ann kids) bound pool))))))))

def crossCutLawProof (k : Nat) (driver : Program 3) (ledger dir g i table log book ctx deps ann kids slots pc F o R W bound pool : Term n) :
    Proof Δ (crossCutLaw k driver ledger dir g i table log book ctx deps ann kids slots pc F o R W bound pool) := by
  unfold crossCutLaw
  repeat apply Proof.impIntro
  exact crossCut (ledger := ledger) (dir := dir) (g := g) (i := i) (table := table) (log := log) (book := book) (ctx := ctx) (deps := deps) (ann := ann) (kids := kids) (slots := slots) (pc := pc) (F := F) (o := o) (R := R) (W := W) (bound := bound) (pool := pool)
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def crossCutInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (crossCutLaw k driver
      (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9)
      (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact crossCutLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _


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
