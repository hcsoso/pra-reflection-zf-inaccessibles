import TimeTravelZF.BoundaryTableArchiveAfter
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

def afterChild (k : Nat) (policy : Program 3) (g i pc w c : Term n) (src : Row n)
    (old : Proof Δ (valid log ledger book dir vault shelf))
    (hit : Proof Δ (pointsTo log (size log) f t r))
    (ask : Proof Δ (mem (Links.context r) (Exit.neg h))) :
    Proof Δ (access (finalLog k policy g i log pc w c src) (ledgerAfter k policy g i ledger)
      book (twiceZero dir) (twiceZero vault) (twiceZero shelf)
      (Links.number r) h (childNote r h) (childRef r h)) := by
  have out := advance k policy g i pc w c src old
  let dst := finalLog k policy g i log pc w c src
  have moved : Proof Δ (pointsTo dst (size dst) f t r) :=
    Mixed.laterHit _ (Mixed.laterHit _ hit)
  exact descend out moved ask

def returnLaw (k : Nat) (policy : Program 3) (g i pc w c regs₀ log ledger book dir vault shelf f t r h : Term n) :=
  let src := Generate.decode regs₀
  Formula.imp (valid log ledger book dir vault shelf)
    (.imp (pointsTo log (size log) f t r)
    (.imp (mem (Links.context r) (Exit.neg h))
      (access (finalLog k policy g i log pc w c src) (ledgerAfter k policy g i ledger)
        book (twiceZero dir) (twiceZero vault) (twiceZero shelf)
        (Links.number r) h (childNote r h) (childRef r h))))

def returnInPRA (k : Nat) (policy : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (returnLaw k policy
       (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact afterChild k policy _ _ _ _ _ _ (.logical (.premise (.succ (.succ .zero))))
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
