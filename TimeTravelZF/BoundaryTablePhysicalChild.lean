import TimeTravelZF.BoundaryTablePhysicalAfter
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

namespace PhysicalBook
open Saved
open Saved.Dependencies (datum context fields terms unpair)
open Travel (size)
variable {book row : Term n} {src₀ dst₀ : Row n}

open Saved.Dependencies.Scope
open Saved.Dependencies.Scope.Coverage (indexOf)
variable {ledger dir vault shelf : Term n}

def state (k : Nat) (N p table log ledger book dir vault shelf : Term n) :=
  Formula.conj (checked k N p table log book) (ArchiveRows.valid log ledger book dir vault shelf)

def child (k : Nat) (N p table log ledger book dir vault shelf t r h : Term n) :=
  let z := Env.get book (indexOf r (Env.get dir (Links.number r)) h)
  Formula.conj
    (ArchiveRows.access log ledger book dir vault shelf (Links.number r) h (childNote r h) (childRef r h))
    (valid k N p table log (Links.number r) h (childValue t r h) (childNote r h) (childRef r h)
      (fst (snd (snd (fst z))))
      (snd (snd (snd (fst z))))
      (fst (fst (snd z)))
      (fst (snd (fst (snd z))))
      (snd (snd (fst (snd z))))
      (fst (fst (snd (snd z))))
      (snd (fst (snd (snd z))))
      (fst (snd (snd (snd z))))
      (snd (snd (snd (snd z)))))

def selectChild (old : Proof Δ (state k N p table log ledger book dir vault shelf))
    (hit : Proof Δ (pointsTo log j f t r))
    (ask : Proof Δ (mem (Links.context r) (Exit.neg h))) :
    Proof Δ (child k N p table log ledger book dir vault shelf t r h) := by
  have index := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  have slot := Coverage.read (Coverage.Directory.retrieve index hit) ask
  exact .conjIntro (ArchiveRows.descend (.conjRight old) hit ask) (read (.conjLeft old) slot)

def continued (k : Nat) (policy : Program 3)
    (g i table log pc w c ledger book dir vault shelf f t r h : Term n) (src : Row n) :=
  let dst := Batch.Mixed.now k policy g (Ordinary.bump 4 i)
  let N := (header g).budget
  let out := finalLog k policy g i log pc w c src
  let more := ArchiveRows.ledgerAfter k policy g i ledger
  let dir' := ArchiveRows.twiceZero dir
  let vault' := ArchiveRows.twiceZero vault
  let shelf' := ArchiveRows.twiceZero shelf
  Formula.conj (state k N dst.log table out more book dir' vault' shelf')
    (.imp (pointsTo log (size log) f t r)
      (.imp (mem (Links.context r) (Exit.neg h))
        (child k N dst.log table out more book dir' vault' shelf' t r h)))

def continueAt (pc w c f t r h : Term n)
    (step : Proof Δ (matchesRow (Batch.Mixed.now k policy g (.unary .succ i))
      (History.Insertion.issue k (header g) src₀ x)))
    (post : Proof Δ (Batch.Mixed.post k policy g i p b))
    (old : Proof Δ (state k (header g).budget src₀.log table log ledger book dir vault shelf)) :
    Proof Δ (continued k policy g i table log pc w c ledger book dir vault shelf f t r h src₀) := by
  let out := finalLog k policy g i log pc w c src₀
  have next := Proof.conjIntro (after pc w c step post (.conjLeft old))
    (ArchiveRows.advance k policy g i pc w c src₀ (.conjRight old))
  let H := pointsTo log (size log) f t r
  let A := mem (Links.context r) (Exit.neg h)
  have hit : Proof (H :: Δ) H := .logical (.premise .zero)
  have newer : Proof (H :: Δ) (pointsTo out (size out) f t r) :=
    Mixed.laterHit _ (Mixed.laterHit _ hit)
  exact .conjIntro next (.impIntro (.impIntro
    (selectChild (PRA.under A (PRA.under H next)) (PRA.under A newer) (.logical (.premise .zero)))))

end PhysicalBook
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
