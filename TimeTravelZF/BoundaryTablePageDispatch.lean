import TimeTravelZF.BoundaryTablePageRelease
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

open Travel (size)
open Copy
namespace Pages
open Support.Check (which demandAt)
open Support.Check.Origin (insertionFact emptyData leftHole rightHole)
variable {labels : Term n}

def atPacket (side : Bool) (k : Nat) (N s labels v q log f p b pc w : Term n) :=
  let x := Series.handle k N p b .zero 0
  let z := Series.handle k N p b .zero 1
  let t := packetNote k v q (specialNote k N p b pc w)
    (time k N p b .zero 0) (time k N p b .zero 1) N (indices x) (indices z)
  released side N s labels t (specialRef log f)

def dispatch (k : Nat) (policy : Program 3) (g i p b log pc labels w c : Term n) (src : Row n) :=
  let N := (header g).budget
  let first := Batch.Mixed.now k policy g (.unary .succ i)
  let second := Batch.Mixed.now k policy g (Ordinary.bump 2 i)
  let dst := Batch.Mixed.now k policy g (Ordinary.bump 4 i)
  let s := snapshot k dst.log dst.board
  let v := Batch.Mixed.callerPage k N p b
  let q := Batch.Mixed.callerFields k N p b
  let left := triggerFrame 3 w (width k src.board) c (size src.log)
  let right := triggerFrame 4 w (width k src.board) c (size src.log)
  let log₁ := nextLog k N log (leftHole c) first.log (debit first.board) pc left
  let updated := labelsAfter labels w c
  Formula.conj (atPacket false k N s updated v q log (leftHole c) first.log (debit first.board) pc left)
    (atPacket true k N s updated v q log₁ (rightHole c) second.log (debit second.board) pc right)

def coherent (k : Nat) (N log labels : Term n) (src : Row n) :=
  Formula.conj (.eq (size labels) (size src.log))
    (.conj (safeLog N labels log) (valid k N src.log src.board log))

def afterReturn (k : Nat) (policy : Program 3) (g i p b table log pc labels w c : Term n) (src : Row n) :=
  let N := (header g).budget
  let dst := Batch.Mixed.now k policy g (Ordinary.bump 4 i)
  let out := finalLog k policy g i log pc w c src
  Formula.imp (coherent k N log labels src)
    (.conj (coherent k N out (labelsAfter labels w c) dst)
      (.conj (result k policy g (.unary .succ i) p b table log pc labels w c src)
        (dispatch k policy g i p b log pc labels w c src)))

set_option maxHeartbeats 950000 in
def readBoth (data : Proof Δ (annotated k policy g i p b table log pc labels w c src))
    (pages : Proof Δ (update k policy g i log pc w c src)) :
    Proof Δ (afterReturn k policy g i p b table log pc labels w c src) := by
  let P := coherent k (header g).budget log labels src
  have old : Proof (P :: Δ) P := .logical (.premise .zero)
  have out := Proof.impElim (Proof.impElim (PRA.under P data) (.conjLeft old))
    (.conjLeft (.conjRight old))
  have mem := Proof.impElim (PRA.under P pages) (.conjRight (.conjRight old))
  have safe := Proof.conjRight (Proof.conjRight out)
  have both := Proof.conjRight (Proof.conjLeft out)
  have left := fromPacket false mem safe (Proof.conjLeft both)
    (Support.Check.savedTag w (width k src.board) (size src.log) c 3)
  have right := fromPacket true mem safe (Proof.conjRight both)
    (Support.Check.savedTag w (width k src.board) (size src.log) c 4)
  exact .impIntro (.conjIntro (.conjIntro (.conjLeft (.conjRight out)) (.conjIntro safe mem))
    (.conjIntro (.conjLeft out) (.conjIntro left right)))

end Pages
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
