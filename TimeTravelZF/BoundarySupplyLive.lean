import TimeTravelZF.BoundarySupplyChecked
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

/-- The projection of a roof keeps its time, credit and history. -/
def roof (t c h : Term n) := pair (.one : Term n) (pair t (pair c h))

def readRoof (ds : Proof Δ (.eq s (entries k b)))
    (hit : Proof Δ (Return.ordinary k b x (dot l .one t c h))) :
    Proof Δ (Travel.slot s x (roof t c h)) := by
  have hx := Paste.boundOf hit
  have value := (Prefix.Check.readerEq (Δ := Δ) k x b).eqTrans
    ((Projection.hasDot hit).eqTrans (pairFields.right _ _))
  exact (mapTwo Lists.lookup ds (.refl _)).eqTrans
    ((mappedSlot (Prefix.Check.reader k) b (Travel.Agreement.rangeSlot hx)).eqTrans
      (mapOne .succ value))

def timeEq (t c h : Term n) : Proof Δ (.eq (Travel.stamp (roof t c h)) t) :=
  leftField (pairFields.right _ _)

def creditEq (t c h : Term n) : Proof Δ (.eq (Travel.credit (roof t c h)) c) :=
  leftField (rightField (pairFields.right _ _))

def historyEq (t c h : Term n) : Proof Δ (.eq (Travel.history (roof t c h)) h) :=
  rightField (rightField (pairFields.right _ _))

def pageSize (ds : Proof Δ (.eq (fst past) (entries k u))) :
    Proof Δ (.eq (Travel.width past) (width k u)) :=
  (mapOne Lists.size ds).eqTrans ((View.mappedSize _ _ _).eqTrans (Travel.Birth.rangeSize _))

def physicalMarker (A B c : Term n)
    (first : Proof Δ (.eq C (indices j)))
    (last : Proof Δ (.eq D (Travel.snoc C x))) :
    Travel.Marker Δ x j (roof A c C) (roof B c D) := by
  have hist := historyEq (Δ := Δ) A c C
  exact ⟨pairFields.left _ _,pairFields.left _ _,
    (mapOne Lists.size (hist.eqTrans first)).eqTrans (Travel.Birth.rangeSize _),
    (historyEq B c D).eqTrans (last.eqTrans (mapTwo Arithmetic.Program.Batch.extend (.refl _) hist.symmEq))⟩

/-- Only dots and the equality diagram enter the live part of a denial.
The saved page's controls are left free for the source funding check. -/
def live (link : Link Δ k N p b x z u j l A B c C D)
    (ds : Proof Δ (.eq (Travel.dots s) (entries k b)))
    (graph : Proof Δ (.eq (Travel.graph s) (fst (parts b))))
    (archive : Proof Δ (Travel.slot (fst s) B past))
    (pageDots : Proof Δ (.eq (fst past) (entries k u)))
    (first : Proof Δ (.eq C (indices j)))
    (last : Proof Δ (.eq D (Travel.snoc C x)))
    (funds : Proof Δ (Internal.lower c (Funding.required f))) :
    Proof Δ (Denials.live N s x z j (roof A c C) (roof B c D) past (roof A N (indices j)) f) := by
  have located : Travel.Located Δ s x z j (roof A c C) (roof B c D) :=
    ⟨readRoof ds link.key, readRoof ds link.marker, physicalMarker _ _ _ first last⟩
  have paid : Travel.Reserve Δ N s x z j (roof A c C) (roof B c D) past
      (roof A N (indices j)) (Funding.required f) :=
    ⟨located,(mapTwo Lists.lookup (.refl _) (timeEq _ _ _)).eqTrans archive,
      readRoof pageDots link.pivot,creditEq _ _ _,
      replaceBound (creditEq _ _ _).symmEq (.refl _) funds⟩
  exact .conjIntro (Denials.pack paid) (changeMem graph link.selfLink)

def liveAt (link : Link Δ k N p b x z u j l A B c C D)
    (first : Proof Δ (.eq C (indices j)))
    (last : Proof Δ (.eq D (Travel.snoc C x)))
    (funds : Proof Δ (Internal.lower c (Funding.required f))) :
    Proof Δ (Denials.live N (snapshot k p b) x z j (roof A c C) (roof B c D)
      (Prefix.Check.body k u) (roof A N (indices j)) f) :=
  live link (Prefix.Check.dotsEq _ _ _) (mapOne .leftCode (Prefix.Check.graphEq _ _ _))
    (pageSlot k b link.past) (pairFields.left _ _) first last funds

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
