import TimeTravelZF.BoundarySupplyShiftRows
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

namespace Copy


def keyEq (link : Link Δ k N p b x z u j l A B c C D)
    (old : Proof Δ (Denials.live N (snapshot k p b) x z j a d past pivot f)) :
    Proof Δ (.eq a (roof A c C)) :=
  let h := Denials.unpack (Proof.conjLeft old)
  (Inputs.value h.live.key).symmEq.eqTrans (Inputs.value (readRoof (Prefix.Check.dotsEq _ _ _) link.key))

def markEq (link : Link Δ k N p b x z u j l A B c C D)
    (old : Proof Δ (Denials.live N (snapshot k p b) x z j a d past pivot f)) :
    Proof Δ (.eq d (roof B c D)) :=
  let h := Denials.unpack (Proof.conjLeft old)
  (Inputs.value h.live.mark).symmEq.eqTrans (Inputs.value (readRoof (Prefix.Check.dotsEq _ _ _) link.marker))

def marker (k : Nat) (v q A B c : Term n)
    (len : Proof Δ (.eq (size C) j)) (last : Proof Δ (.eq D (Travel.snoc C x))) :
    Travel.Marker Δ (Merge.image k v x) j (newKey k v q A c C) (newKey k v q B c D) := by
  have h := historyEq (Δ := Δ) A (remaining c q) (translated k v C)
  have length := (mapOne Lists.size h).eqTrans
    ((View.mappedSize (Machine.Trip.shift k) C (Merge.count v)).eqTrans len)
  have next := (mapTwo (Lists.transform (Machine.Trip.shift k)) last (.refl (Merge.count v))).eqTrans
    ((Ledger.Minimum.snocLaw _).prove (Ledger.Minimum.snocRules _) C x (Merge.count v))
  exact ⟨pairFields.left _ _,pairFields.left _ _,length,
    (historyEq _ _ _).eqTrans (next.eqTrans
      (mapTwo Arithmetic.Program.Batch.extend (.refl _) h.symmEq))⟩

def live (v : Term n)
    (link : Link Δ k N p b x z u j l A B c C D)
    (old : Proof Δ (Denials.live N (snapshot k p b) x z j a d past pivot f))
    (room : Proof Δ (Internal.lower (Merge.cap q) (required f))) :
    Proof Δ (Denials.live N (snapshot k p (Merge.output k v b q))
      (Merge.image k v x) (Merge.image k v z) j
      (newKey k v q A c C) (newKey k v q B c D) past pivot f) := by
  let dst := Merge.output k v b q
  have src := Denials.unpack (Proof.conjLeft old)
  have key := keyEq link old
  have mark := markEq link old
  have h1 := rightField (rightField (rightField key))
  have h2 := rightField (rightField (rightField mark))
  have len := (mapOne Lists.size h1.symmEq).eqTrans src.live.shape.length
  have last := h2.symmEq.eqTrans (src.live.shape.last.eqTrans
    (mapTwo Arithmetic.Program.Batch.extend (.refl _) h1))
  have next := link.copyRight v q
  have ds := Prefix.Check.dotsEq (Δ := Δ) (archive k p) k dst
  have located : Travel.Located Δ (snapshot k p dst) (Merge.image k v x) (Merge.image k v z) j
      (newKey k v q A c C) (newKey k v q B c D) :=
    ⟨readRoof ds next.key, readRoof ds next.marker, marker _ _ _ _ _ _ len last⟩
  have ar : Proof Δ (.eq (fst (snapshot k p dst)) (fst (snapshot k p b))) :=
    (pairFields.left _ _).eqTrans (pairFields.left _ _).symmEq
  have stamp := (timeEq (Δ := Δ) B (remaining c q) (translated k v D)).eqTrans
    (leftField (rightField mark)).symmEq
  have page := (mapTwo Lists.lookup ar stamp).eqTrans src.page
  have credit := replaceBound (leftField (rightField (rightField key))) (.refl _) src.creditBound
  have bound := replaceBound (creditEq A (remaining c q) (translated k v C)).symmEq (.refl _)
    (Reserve.floor credit room)
  exact .conjIntro (Denials.pack ⟨located,page,src.origin,src.full,bound⟩)
    (changeMem (mapOne .leftCode (Prefix.Check.graphEq _ _ _)) next.selfLink)

end Copy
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
