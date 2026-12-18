import TimeTravelZF.BoundarySupplyTicket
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


def relation (first : Proof Δ (.eq (Travel.history a) (indices j)))
    (second : Proof Δ (.eq (Travel.history v) (indices j)))
    (page : Proof Δ (.eq (Travel.width u) (.unary .succ j)))
    (room : Proof Δ (Internal.lower (Travel.Birth.count s) j))
    (diag : Proof Δ (Color.Checked.diagonal s))
    (early : Proof Δ (validAt j i)) :
    Proof Δ (Travel.Agreement.linked s u a v i i i) := by
  have hit := Travel.Agreement.rangeSlot early
  have old := (mapTwo Lists.lookup second (.refl _)).eqTrans hit
  have now := (mapTwo Lists.lookup first (.refl _)).eqTrans hit
  have left := replaceBound page.symmEq (.refl _) (withinPrev (incBound early))
  have right := extendBound room early
  have eq := Color.Checked.read diag right
  exact Travel.Agreement.link old now left right right (.conjLeft (.conjRight (.conjRight eq)))

def rows (first : Proof Δ (.eq (Travel.history a) (indices j)))
    (second : Proof Δ (.eq (Travel.history v) (indices j)))
    (page : Proof Δ (.eq (Travel.width u) (.unary .succ j)))
    (room : Proof Δ (Internal.lower (Travel.Birth.count s) j))
    (diag : Proof Δ (Color.Checked.diagonal s))
    (early : Proof Δ (Env.live j h)) :
    Proof Δ (ObjectWalk.Mixed.exactRows s u a v h h h) := by
  refine .conjIntro (Inputs.build (.refl _) (.refl _) (.impIntro ?_))
    (Inputs.build (.refl _) (.refl _) (.impIntro ?_))
  · exact Rows.encode (relation (PRA.under _ first) (PRA.under _ second)
      (PRA.under _ page) (PRA.under _ room) (PRA.under _ diag) (Env.everyIndex (PRA.under _ early) _))
  · exact Rows.lookupRow ((mapTwo Lists.lookup (PRA.under _ first) (.refl _)).eqTrans
      (rangeSlot (Env.everyIndex (PRA.under _ early) _)))

def freshRows {offset : Nat}
    (fresh : Proof Δ (ChoiceBatch.fresh k N p b i S t offset))
    (diag : Proof Δ (Color.Checked.diagonal (snapshot k S t)))
    (early : Proof Δ (Env.live (Series.handle k N p b i offset) h)) :
    let x := Series.handle k N p b i offset
    let v := roof (time k N p b i offset) N (indices x)
    let page := Prefix.Check.body k (Series.body k N p b i (offset+1))
    Proof Δ (ObjectWalk.Mixed.exactRows (snapshot k S t) page v v h h h) := by
  have room := withinPrev (Prefix.Check.live (archive k S) (ChoiceBatch.unpack fresh).bound)
  exact rows (historyEq _ _ _) (historyEq _ _ _)
    ((pageSize (pairFields.left _ _)).eqTrans (Series.next k N p b i offset)) room diag early

def blank (test : Program 2) (s : Term n) (eq : Proof Δ (.eq h .zero)) :
    Proof Δ (Inputs.aligned test s h h h) :=
  .conjIntro (.refl _) (.conjIntro (.refl _)
    ((mapTwo (Inputs.check (Inputs.inspect test)) ((mapOne Lists.size eq).eqTrans sizeNil)
      (.refl _)).eqTrans (Inputs.empty _ _)))

def noObjects (s u a v : Term n) :
    let h := Env.obj Reindex.emptyFrame
    Proof Δ (ObjectWalk.Mixed.exactRows s u a v h h h) :=
  .conjIntro (blank _ _ Ledger.emptyObjects) (blank _ _ Ledger.emptyObjects)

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
