import TimeTravelZF.BoundaryTableNestedBankSearch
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

open Prefix.Check (view)
open Ledger (flagAt timeAt)
def present (k : Nat) (b : Term n) := marked k b (point k b)

def begin (k : Nat) (policy : Program 3) (a : Term n) :
    Proof Δ (present k (Batch.Mixed.now k policy (SourceBudget.input k a) .zero).board) := by
  have data := physicalAtStart (Δ := Δ) k policy a
  have raw := Prefix.Check.ordinary .zero data.hi data.insert
  exact found (.conjIntro data.hi (.conjIntro (leftField raw) (leftField (rightField raw))))

def transport (same : Proof Δ (Identity.agree k b x u y))
    (hy : Proof Δ (inBoard k u y)) (h : Proof Δ (marked k b x)) :
    Proof Δ (present k u) := by
  have e := Projection.related (Prefix.Check.dotsEq .zero _ _) (Prefix.Check.dotsEq .zero _ _)
    (Proof.conjLeft h) hy same
  exact found (.conjIntro hy (.conjIntro
    ((Proof.conjLeft e).symmEq.eqTrans (.conjLeft (.conjRight h)))
    ((Proof.conjRight e).symmEq.eqTrans (.conjRight (.conjRight h)))))

def trip (u q : Term n) (old : Proof Δ (present k b)) :
    Proof Δ (present k (Merge.output k u b q)) := by
  have hx := Proof.conjLeft old
  have hy := moved u q hx
  exact transport (Identity.intro hx hy (Identity.copied u q hx)) hy old

def ordinaryPoint (h : Proof Δ (marked k b x)) :
    Proof Δ (Internal.lower x (.numeral k)) := by
  refine casesOf (Internal.compare x (.numeral k)) assumeEq ?_
  have lt : Proof (upper x (.numeral k) :: Δ) (slotBound k x) := PairRange.strictBound assumeEq
  exact .absurd (.impElim (.succNotZero .zero) ((Prefix.Check.permanent .zero b lt).symmEq.eqTrans
    (PRA.under _ (.conjLeft (.conjRight h)))))

def preserve (hy : Proof Δ (inBoard k u (point k b)))
    (save : ∀ {d : Term n}, Proof Δ (Return.ordinary k b (point k b) d) →
      Proof Δ (Return.ordinary k u (point k b) d))
    (old : Proof Δ (present k b)) : Proof Δ (present k u) := by
  have hx := Proof.conjLeft old
  have hit := actualSlot hx (ordinaryPoint old)
  have same := (Identity.raw hit).eqTrans (Identity.raw (save hit)).symmEq
  exact transport (Identity.intro hx hy same) hy old

def dotsChange (eq : Proof Δ (.eq (fst u) (fst b))) (old : Proof Δ (present k b)) :
    Proof Δ (present k u) := by
  have len := (Permanent.widthEq (Δ := Δ) k u).eqTrans
    ((mapTwo .add (.refl _) (mapOne Lists.size eq)).eqTrans (Permanent.widthEq _ _).symmEq)
  refine preserve (replaceBound len.symmEq (.refl _) (.conjLeft old)) ?_ old
  intro d hit
  have le := ordinaryBound hit
  exact (Return.readEq _ le).eqTrans ((mapTwo Lists.lookup eq (.refl _)).eqTrans
    ((Return.readEq _ le).symmEq.eqTrans hit))

def change (eq : Proof Δ (.eq u b)) (old : Proof Δ (present k b)) : Proof Δ (present k u) :=
  dotsChange (mapOne .leftCode eq) old

def charge (old : Proof Δ (present k b)) : Proof Δ (present k (Command.debit b)) :=
  dotsChange (pairFields.left _ _) old

def birth (N p c i f e : Term n) (old : Proof Δ (present k b)) :
    Proof Δ (present k (afterBirth k N p b c (tag i f e))) :=
  preserve (Reserve.after _ _ _ _ _ _ (.conjLeft old)) (fun hit => Return.old _ _ _ _ _ _ hit) old

def series (N p i : Term n) (len : Nat) (old : Proof Δ (present k b)) :
    Proof Δ (present k (Series.body k N p b i len)) := by
  induction len with
  | zero => exact old
  | succ _ ih => exact birth _ _ _ _ _ _ ih

def supply (p : Term n) (old : Proof Δ (present k b)) (hit : Proof Δ (Travel.slot labels two Ledger.bank)) :
    Proof Δ (Ledger.Facts.supply labels (snapshot k p b) (point k b)) := by
  have hx := Proof.conjLeft old
  have eq := (Prefix.Check.read (archive k p) hx).eqTrans (Prefix.Check.read .zero hx).symmEq
  have time := (mapOne .leftCode (mapOne .rightCode eq)).eqTrans (.conjRight (.conjRight old))
  exact .conjIntro (Prefix.Check.live _ hx)
    (.conjIntro ((mapOne .leftCode eq).eqTrans (.conjLeft (.conjRight old)))
      ((mapTwo Lists.lookup (.refl _) time).eqTrans hit))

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
