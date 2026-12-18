import TimeTravelZF.BoundaryTableKeepCopy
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

def carry (v : Term n)
    (link : Link Δ k N p b (keyDot t) (markDot t) u (Annotation.origin t) l A B c C D)
    (old : Proof Δ (ByTable.holds N table (snapshot k p b) log f x t r w m))
    (room : Proof Δ (Internal.lower (Merge.cap q) (required f))) :
    Proof Δ (ByTable.holds N table (snapshot k p (Merge.output k v b q)) log f
      (payload k v t) (packetNote k v q t A B c C D) r w (translated k v m)) := by
  have val := Proof.conjRight (Proof.conjLeft old)
  have saved := Proof.conjLeft val
  have use := Proof.conjRight val
  have current := Proof.conjRight use
  have hist := rightField (rightField (rightField (keyEq link current)))
  have hit := Proof.conjLeft (Proof.conjRight old)
  have src := Proof.conjRight (Proof.conjRight old)
  have frame := Proof.conjRight src
  have ready := Proof.conjRight frame
  have rel := Copy.rows v q A c hist (Proof.conjLeft ready)
  have field := Support.Check.header (Δ := Δ) (Merge.image k v (keyDot t)) (Merge.image k v (markDot t))
    (Annotation.origin t) (newKey k v q A c C) (newKey k v q B c D)
    (Annotation.page t) (Annotation.pivot t) (counter t) (Annotation.left t)
    (Annotation.frame t) (Annotation.deps t)
  have target : Proof Δ (.eq (Links.target (packetNote k v q t A B c C D) r) (Links.target t r)) :=
    Links.encoded _ _ _ _ _ _ _ _ _ _ _ _
  exact .conjIntro (construct _ _ (.conjIntro saved (.conjIntro (.conjLeft use) (Copy.live v link current room))))
    (.conjIntro (.conjIntro (.conjLeft hit) (.conjIntro
      ((Proof.conjLeft (.conjRight hit)).eqTrans (mapOne .succ target.symmEq))
      (.conjRight (.conjRight hit))))
    (.conjIntro (.conjLeft src) (.conjIntro ((Proof.conjRight field).eqTrans (.conjLeft frame))
      (.conjIntro (ObjectWalk.Mixed.onEncoded _ _ _ _ _ _ _ _ rel)
        ((maskEq k v m).eqTrans (.conjRight ready))))))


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
