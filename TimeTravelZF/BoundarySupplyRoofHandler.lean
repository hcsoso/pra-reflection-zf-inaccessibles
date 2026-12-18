import TimeTravelZF.BoundarySupplyRoofGeometry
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

def supplied (k : Nat) (driver : Program 3) (ledger dir g i table log book ctx deps ann kids slots bound pool z j : Term n) :=
  Formula.conj (effect k driver g i z j)
    (.conj (Stage.ready k driver ledger dir g (.unary .succ i) table log book ctx deps ann kids slots)
      (live k driver g (.unary .succ i) table log bound pool))

def supply (all : Proof Δ (Stage.ready k driver ledger dir g i table log book ctx deps ann kids slots))
    (active : Proof Δ (live k driver g i table log bound pool))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof j))))
    (fuel : Proof Δ (nonzeroTerm (Frame.fuel (here k driver g i).board)))
    (ok : Proof Δ (Frame.inside k (here k driver g i).board z j)) :
    Proof Δ (supplied k driver ledger dir g i table log book ctx deps ann kids slots bound pool z j) := by
  have out := provide (.conjLeft (.conjRight all)) cmd fuel ok
  have done := Proof.conjLeft out
  exact .conjIntro out (.conjIntro (staged done all) (allActive done active))

def supplyLaw (k : Nat) (driver : Program 3) (ledger dir g i table log book ctx deps ann kids slots bound pool z j : Term n) :=
  Formula.imp (Stage.ready k driver ledger dir g i table log book ctx deps ann kids slots)
    (.imp (live k driver g i table log bound pool)
    (.imp (.eq (inputAt k driver g i) (askDraw (Permanent.roof j)))
    (.imp (nonzeroTerm (Frame.fuel (here k driver g i).board))
    (.imp (Frame.inside k (here k driver g i).board z j)
      (supplied k driver ledger dir g i table log book ctx deps ann kids slots bound pool z j)))))

def supplyLawProof (k : Nat) (driver : Program 3) (ledger dir g i table log book ctx deps ann kids slots bound pool z j : Term n) :
    Proof Δ (supplyLaw k driver ledger dir g i table log book ctx deps ann kids slots bound pool z j) := by
  unfold supplyLaw
  repeat apply Proof.impIntro
  exact supply (ledger := ledger) (dir := dir) (g := g) (i := i) (table := table) (log := log) (book := book) (ctx := ctx) (deps := deps) (ann := ann) (kids := kids) (slots := slots) (bound := bound) (pool := pool) (z := z) (j := j)
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def supplyInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (supplyLaw k driver
      (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8)
      (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact supplyLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _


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
