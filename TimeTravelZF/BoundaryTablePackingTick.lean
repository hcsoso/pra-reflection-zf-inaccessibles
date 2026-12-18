import TimeTravelZF.BoundaryTablePackingMixed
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

namespace Packing
open Travel (snoc)
variable {slots zs : Term n}

open Cert.Vault
variable {φ : Aux.F}

def tickState (now : Proof Δ (current k (compile k driver) g i))
    (tick : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))))
    (ok : Proof Δ (Ordinary.entry (here k driver g i).board h))
    (old : Proof Δ (state k N (here k driver g i).log table log ledger book dir vault shelf)) :
    Proof Δ (state k N (here k driver g (.unary .succ i)).log table log ledger book dir vault shelf) := by
  let b := (here k driver g i).board
  have plan := roofPlan (k := k) (Δ := Δ) (debit b) (i := .zero) (fitOfGap (zeroAdd _))
  have step := Command.draw now tick (Frame.paid (Ordinary.live ok)) plan
  have next := Proof.conjRight (.conjRight (.conjRight step))
  exact .conjIntro (rebase (.conjLeft next) (extendArchive _ (.conjLeft old))) (.conjRight old)

def tickChild (now : Proof Δ (current k (compile k driver) g i))
    (tick : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))))
    (ok : Proof Δ (Ordinary.entry (here k driver g i).board h))
    (old : Proof Δ (onPage k (header g).budget (here k driver g i).log (here k driver g i).board
      table log f x t r w m u l A B c C D)) :
    let dst := here k driver g (.unary .succ i)
    Proof Δ (onPage k (header g).budget dst.log dst.board table log f x t r w m u l A B c C D) := by
  let b := (here k driver g i).board
  have plan := roofPlan (k := k) (Δ := Δ) (debit b) (i := .zero) (fitOfGap (zeroAdd _))
  have step := Command.draw now tick (Frame.paid (Ordinary.live ok)) plan
  have next := Proof.conjRight (.conjRight (.conjRight step))
  let e := Term.binary (Machine.upperEdges k) (debit b) .zero
  have link := ChoiceBatch.unpack (Proof.conjLeft (Proof.conjRight old))
  have advanced := link.pay.add .zero .zero .one e
  have value := TableCopy.birth (header g).budget .zero .zero .one e (TableCopy.pay (.conjLeft old))
  exact .conjIntro (TableCopy.change (Paste.viewEq k (.conjLeft next) (.conjRight next)) value)
    (.conjIntro (advanced.change (.conjLeft next) (.conjRight next)).give (.conjRight (.conjRight old)))

end Packing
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
