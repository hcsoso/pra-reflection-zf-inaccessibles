import TimeTravelZF.BoundaryTableShiftCopy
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

open Copy
variable {src₀ dst₀ : Row n}

def registered (k : Nat) (N : Term n) (src : Row n)
    (table log f x t r w m u l A B c C D : Term n) :=
  Formula.conj (ByTable.holds N table (snapshot k src.log src.board) log f x t r w m)
    (ChoiceBatch.linked k N src.log src.board (keyDot t) (markDot t) u (Annotation.origin t) l A B c C D)

def copied (k : Nat) (N : Term n) (dst : Row n)
    (v q table log f t r w m u l A B c C D : Term n) :=
  registered k N dst table log f (payload k v t) (packetNote k v q t A B c C D)
    r w (translated k v m) u l A B (remaining c q) (translated k v C) (translated k v D)

def shift (old : Proof Δ (registered k N src₀ table log f x t r w m u l A B c C D))
    (pages : Proof Δ (.eq dst₀.log src₀.log))
    (board : Proof Δ (.eq dst₀.board (Merge.output k v src₀.board q)))
    (room : Proof Δ (Internal.lower (Merge.cap q) (required f))) :
    Proof Δ (copied k N dst₀ v q table log f t r w m u l A B c C D) := by
  have link := ChoiceBatch.unpack (Proof.conjRight old)
  have dst := (link.copyRight v q).change pages board
  have next := TableCopy.carry v link (.conjLeft old) room
  exact .conjIntro (change (Paste.viewEq k pages board) next)
    (encodedRegistration _ _ _ _ _ _ _ _ dst)

def keepDraw (old : Proof Δ (registered k (header g).budget (Batch.Mixed.now k policy g i)
      table log f x t r w m u l A B c C D))
    (step : Proof Δ (Batch.Mixed.pairResult k policy g i)) :
    Proof Δ (registered k (header g).budget (Batch.Mixed.now k policy g (.unary .succ i))
      table log f x t r w m u l A B c C D) := by
  have data := Proof.conjRight (Proof.conjRight step)
  have pages := Proof.conjLeft data
  have board := Proof.conjLeft (Proof.conjRight data)
  have next := series .zero 2 (pay (Proof.conjLeft old))
  have link := (ChoiceBatch.unpack (Proof.conjRight old)).pay.series .zero 2
  exact .conjIntro (change (Paste.viewEq k pages board) next) (link.change pages board).give

def through (old : Proof Δ (registered k (header g).budget (Batch.Mixed.now k policy g i)
      table log f x t r w m u l A B c C D))
    (step : Proof Δ (Batch.Mixed.returned k policy g i p b))
    (room : Proof Δ (Internal.lower (header g).budget (.unary .succ (required f)))) :
    let N := (header g).budget
    let v := Batch.Mixed.callerPage k N p b
    let q := Batch.Mixed.callerFields k N p b
    Proof Δ (copied k N (Batch.Mixed.now k policy g (.unary .succ i))
      v q table log f t r w m u l A B c C D) := by
  have data := Proof.conjRight (Proof.conjRight step)
  have cap := replaceBound (Batch.Mixed.fullCap k (header g).budget p b).symmEq (.refl _)
    (prevAllowance room)
  exact shift old (.conjLeft data) (.conjLeft (.conjRight data)) cap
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
