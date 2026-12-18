import TimeTravelZF.BoundaryTableArchiveRows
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

namespace TableCopy

namespace ArchiveRows
open Travel (size snoc)
open Saved.Dependencies.Scope
open Saved.Dependencies.Scope.Coverage
open Cert.Vault
variable {ledger book dir vault shelf slots zs : Term n}

def access (log ledger book dir vault shelf i f t r : Term n) :=
  Formula.conj (pointsTo log i f t r)
    (.conj (Ledger.refers ledger t (Links.number r) (Links.context r) (notes r))
    (.conj (Coverage.complete book t r (Env.get dir (Links.number r)))
    (.conj (Frozen.live (Annotation.frame t) (Links.context r) (notes r) (children r))
      (Frozen.Shadow.covers (Exit.branch (counter t) (Annotation.frame t)) (Links.context r)
        (Env.get vault (Links.number r)) (Env.get shelf (Links.number r))))))

def fetch (old : Proof Δ (valid log ledger book dir vault shelf))
    (hit : Proof Δ (pointsTo log i f t r)) :
    Proof Δ (access log ledger book dir vault shelf i f t r) := by
  have data := Proof.conjRight (Proof.conjRight old)
  exact .conjIntro hit (.conjIntro (.conjLeft (Saved.Dependencies.Scope.strict (.conjLeft old) hit))
    (.conjIntro (Directory.retrieve (.conjLeft (.conjRight old)) hit)
      (.conjIntro (Frozen.fetch (.conjLeft data) hit)
        (Frozen.Shadow.Storage.fetch (.conjRight data) hit))))

def descend (old : Proof Δ (valid log ledger book dir vault shelf))
    (hit : Proof Δ (pointsTo log i f t r))
    (ask : Proof Δ (mem (Links.context r) (Exit.neg h))) :
    Proof Δ (access log ledger book dir vault shelf (Links.number r) h (childNote r h) (childRef r h)) :=
  fetch old (Saved.Dependencies.Scope.request (.conjLeft old) hit ask)

def descendLaw (log ledger book dir vault shelf i f t r h : Term n) :=
  Formula.imp (valid log ledger book dir vault shelf)
    (.imp (pointsTo log i f t r)
      (.imp (mem (Links.context r) (Exit.neg h))
        (access log ledger book dir vault shelf (Links.number r) h (childNote r h) (childRef r h))))

def descendInPRA : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (descendLaw (.var 10) (.var 9) (.var 8) (.var 7) (.var 6)
      (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact descend (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

end ArchiveRows
end TableCopy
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
