import TimeTravelZF.BoundarySupplyDirectory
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

def retarget {s' : Term n} {col : Column} (e : Proof Δ (.eq s' slots))
    (old : Proof Δ (Inputs.aligned (test col) (pair book j) ctx xs slots)) :
    Proof Δ (Inputs.aligned (test col) (pair book j) ctx xs s') := by
  have data := mapTwo .pairCode (.refl (pair book j))
    (mapTwo .pairCode (.refl ctx) (mapTwo .pairCode (.refl xs) e))
  exact .conjIntro (.conjLeft old)
    (.conjIntro ((mapOne Lists.size e).eqTrans (.conjLeft (.conjRight old)))
      ((mapTwo (Inputs.check (Inputs.inspect (test col))) (.refl _) data).eqTrans
        (.conjRight (.conjRight old))))

def saveAt (hit : Proof Δ (Travel.slot dir j slots))
    (all : Proof Δ (covers book j ctx xs ann kids slots)) :
    Proof Δ (condition book dir j u ctx xs ann kids) := by
  have eq := Inputs.value hit
  exact .conjIntro (hit.eqTrans (mapOne .succ eq.symmEq))
    (.conjIntro (retarget eq (.conjLeft all)) (.conjIntro
      (retarget eq (.conjLeft (.conjRight all))) (retarget eq (.conjRight (.conjRight all)))))

def growOne (y : Term n) (old : Proof Δ (Entries.valid inspect (pair book dir) t)) :
    Proof Δ (Entries.valid inspect (pair (Travel.snoc book y) dir) t) := by
  have e := Links.History.unpack (Δ := Δ) t
  have h := decode ((mapTwo inspect e (.refl (pair book dir))).eqTrans old)
  exact (mapTwo inspect e.symmEq (.refl _)).eqTrans
    (encode _ _ (.conjIntro (.conjLeft h) (Coverage.grow y (.conjRight h))))

def grow (y : Term n) (old : Proof Δ (invariant book dir log)) :
    Proof Δ (invariant (Travel.snoc book y) dir log) :=
  .conjIntro (.conjLeft old) (Entries.move (.conjRight old) (fun h => growOne y h))

def keep (slots : Term n) (old : Proof Δ (Entries.valid inspect (pair book dir) t)) :
    Proof Δ (Entries.valid inspect (pair book (Travel.snoc dir slots)) t) := by
  have e := Links.History.unpack (Δ := Δ) t
  have h := decode ((mapTwo inspect e (.refl (pair book dir))).eqTrans old)
  exact (mapTwo inspect e.symmEq (.refl _)).eqTrans
    (encode _ _ (saveAt (Travel.Birth.keep slots (.conjLeft h)) (.conjRight h)))

def store (old : Proof Δ (invariant book dir log))
    (all : Proof Δ (complete book t (reference log F ctx ann kids) slots)) :
    Proof Δ (invariant book (Travel.snoc dir slots)
      (OrdinaryCall.append log t (reference log F ctx ann kids))) := by
  have len := Proof.conjLeft old
  let r := reference log F ctx ann kids
  have num : Proof Δ (.eq (Links.number r) (size log)) := pairFields.left _ _
  have hit := (mapTwo Lists.lookup (.refl (Travel.snoc dir slots))
    (num.eqTrans len)).eqTrans (Travel.Birth.last dir slots)
  exact .conjIntro ((Travel.Birth.length _ _).eqTrans
    ((mapOne .succ len).eqTrans (Travel.Birth.length _ _).symmEq))
    (Entries.append (Entries.move (.conjRight old) (fun h => keep slots h))
      (encode _ _ (saveAt hit all)))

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
