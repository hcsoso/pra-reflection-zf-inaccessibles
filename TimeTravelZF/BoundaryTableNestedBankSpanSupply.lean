import TimeTravelZF.BoundaryTableNestedBankSpanRead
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

namespace Nested
open Track.Batch (baseAt packet images)
open Annotation (consEq)
variable {bound v₀ : Term n}

open Track.Batch (Directed)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (riseSaved)
variable {dst : Row n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

namespace Fresh
variable {shelf : Term n}
open Lowering

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.Positive.FirstCut (pairCommand pairEq)
variable {init : Program 1} {rest decide : Program 3} {one : Bool}

namespace Dispatch

namespace Decode
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (proofValue)

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutWidth)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control renaming recover → recoverCurrent
variable {scanner : Program 3}

namespace SourceLog

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutGrade)

namespace Schedule

namespace Controller
variable {emit : Program 3}

namespace Labels
open Transfer.Dest
open Cert.Vault.Special.Mixed (selectLive selectZero)
open Depth.Ledger
variable {labels : Term n}

namespace BankTrace

namespace Span
open Travel.Birth (boundedEdge)
open Ledger.Facts (pt)

def result (k : Nat) (M p b L x W y j : Term n) :=
  let s := snapshot k (pagesAt k M p b x j) (boardAt k M p b x j)
  let labels := Prefix.tags L j
  let v := plus (width k b) j
  Formula.conj (Prefix.Check.rowValue labels s v (Prefix.Check.trace (width k b) j) j)
    (.conj (Ledger.tagged labels s y Ledger.bank)
      (.conj (boundedEdge s v y)
        (validAt (Travel.Birth.count s) (Bank.owner (Multi.row x W y)))))

/-- Build the row below this particular bank, even if other banks
with the same time stamp occur elsewhere in the board. -/
def supplyRow (M j : Term n) (h : Triple Δ k b x W y) (old : Proof Δ (marked k b y))
    (al : Proof Δ (BankSeed.aligned L p)) :
    Proof Δ (result k M p b L x W y j) := by
  have post := Prefix.fromStart M j h.hx (bankLink h old al)
  have low := Proof.impElim (.impElim (uniformBelow k M p b x W _ j) h.hx) (roofRecord h)
  have live := Numerals.active (success M p j h.hx)
  have top := Proof.conjLeft (Proof.conjRight post)
  have edge := Prefix.composeAt h.hx live (Proof.conjLeft post) top
    (Proof.conjRight (Proof.conjRight low)) (Proof.conjLeft (Proof.conjRight (Proof.conjRight post)))
  let ar := Supply.archive k (pagesAt k M p b x j)
  exact .conjIntro (Prefix.Check.rowAt ar M j h.hx al) (.conjIntro (Prefix.Check.linkTag ar post)
    (.conjIntro (Prefix.Check.edge ar live top edge)
      (replaceBound (.refl _) (mapOne .succ (owner x W y).symmEq) (Prefix.Check.live ar top))))

def respond (N q log M : Term n) (value : Proof Δ (.eq j (Paste.rowLevel w e)))
    (h : Proof Δ (support k b (pt w a))) (old : Proof Δ (marked k b (pt w a)))
    (al : Proof Δ (BankSeed.aligned L p)) :
    let y := pt w a
    let x := below (below y)
    let s := snapshot k (pagesAt k M p b x j) (boardAt k M p b x j)
    Proof Δ (Supply.reply N q s log (Prefix.tags L j) w a e (width k b) j (Multi.row x (below y) y)) := by
  have triple := unpack h
  have row := supplyRow M j triple old al
  have more := Proof.conjRight row
  exact Paste.makeAt N q log value (Prefix.Check.diagonal _ M p j triple.hx)
    (.conjLeft row) (.conjRight (.conjRight more)) (.conjLeft more) (.conjLeft (.conjRight more))

def rowsInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all
      (.imp (support k (.var 5) (.var 4)) (.imp (marked k (.var 5) (.var 4))
        (.imp (BankSeed.aligned (.var 3) (.var 2))
          (result k (.var 1) (.var 2) (.var 5) (.var 3) (below (below (.var 4)))
            (below (.var 4)) (.var 4) (.var 0)))))))))) ) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact supplyRow _ _ (unpack (.logical (.premise (.succ (.succ .zero)))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

end Span

end BankTrace

end Labels

end Controller

end Schedule

end SourceLog

end Decode

end Dispatch

end Fresh
end Shelf
end Nested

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
