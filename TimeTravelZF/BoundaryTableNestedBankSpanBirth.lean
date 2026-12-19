import TimeTravelZF.BoundaryTableNestedBankSpanCheck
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

def atBirth (h : Proof Δ (marked k (afterBirth k N p b c (tag i f e)) (width k b))) :
    Proof Δ (.conj (.eq f .zero) (.eq (size p) two)) := by
  have raw := Prefix.Check.ordinary .zero (Proof.conjLeft h) (Permanent.born k N p b c i f e)
  exact .conjIntro ((leftField raw).symmEq.eqTrans (.conjLeft (.conjRight h)))
    ((leftField (rightField raw)).symmEq.eqTrans (.conjRight (.conjRight h)))

def atOld (hy : Proof Δ (inBoard k b y))
    (h : Proof Δ (marked k (afterBirth k N p b c (tag i f e)) y)) :
    Proof Δ (marked k b y) :=
  previous hy (.conjLeft h) (Identity.keep hy (fun raw => Return.old _ _ _ _ _ _ raw)) h

def append (old : Proof Δ (board k b))
    (new : ∀ {A₁ A₂ A₃ : Formula n}, Proof (A₃ :: A₂ :: A₁ :: Δ) (.eq f .zero) →
      Proof (A₃ :: A₂ :: A₁ :: Δ) (.eq (size p) two) →
      Proof (A₃ :: A₂ :: A₁ :: Δ) (support k (afterBirth k N p b c (tag i f e)) (width k b))) :
    Proof Δ (board k (afterBirth k N p b c (tag i f e))) := by
  refine build ?_
  intro A₁ A₂ y hit
  refine casesOf (Internal.compare y (width k b)) ?_ ?_
  · let A₃ := Internal.lower y (width k b)
    have le := Travel.Birth.predLower (replaceBound (widthAfter k N p b c i f e) (.refl _) (Proof.conjLeft hit))
    have eq := PairRange.antisymm (PRA.under A₃ (replaceBound (predSucc _) (.refl _) le)) assumeEq
    have info := atBirth (moveIndex eq (PRA.under A₃ hit))
    have span := new (.conjLeft info) (.conjRight info)
    exact (unpack span).recover eq.symmEq
  · have h := PRA.under (upper y (width k b)) hit
    have pre := atOld (PairRange.strictBound assumeEq) h
    have before := read (PRA.under _ (PRA.under A₂ (PRA.under A₁ old))) pre
    exact ((unpack before).extendBoard _ _ _ _ _ _).pack

def roofStep (N p c i e : Term n) (old : Proof Δ (board k b)) :
    Proof Δ (board k (afterBirth k N p b c (tag i .one e))) :=
  append old (fun bad _ => .absurd (.impElim (.succNotZero _) bad))

def afterSeed (N c i f e : Term n) (old : Proof Δ (board k b)) (past : Proof Δ (Inputs.inRange p two)) :
    Proof Δ (board k (afterBirth k N p b c (tag i f e))) := by
  refine append old ?_
  intro A₁ A₂ A₃ _ eq
  have neq := PRA.under A₃ (PRA.under A₂ (PRA.under A₁ (diffLive past)))
  exact .absurd (.impElim neq ((mapTwo .sub eq (.refl _)).eqTrans (diffSelf _)))

def changing (ds : Proof Δ (.eq (fst u) (fst b))) (gr : Proof Δ (.eq (down u) (down b)))
    (old : Proof Δ (board k b)) : Proof Δ (board k u) := by
  have len := (Permanent.widthEq (Δ := Δ) k u).eqTrans
    ((mapTwo .add (.refl _) (mapOne Lists.size ds)).eqTrans (Permanent.widthEq _ _).symmEq)
  refine build ?_
  intro A₁ A₂ y hit
  have len' := PRA.under A₂ (PRA.under A₁ len)
  have gr' := PRA.under A₂ (PRA.under A₁ gr)
  have ds' := PRA.under A₂ (PRA.under A₁ ds)
  have move {x : Term n} (le : Proof (A₂ :: A₁ :: Δ) (Internal.lower x (.numeral k)))
      (hx : Proof (A₂ :: A₁ :: Δ) (inBoard k b x)) :
      Proof (A₂ :: A₁ :: Δ) (.eq (Identity.atDot k x b) (Identity.atDot k x u)) := by
    have before := actualSlot hx le
    have later := (Return.readEq u le).eqTrans ((mapTwo Lists.lookup ds' (.refl _)).eqTrans
      ((Return.readEq b le).symmEq.eqTrans before))
    exact (Identity.raw before).eqTrans (Identity.raw later).symmEq
  have hy := Proof.conjLeft hit
  have hb := replaceBound len' (.refl _) hy
  have prev := previous hb hy (move (ordinaryPoint hit) hb) hit
  have h := unpack (read (PRA.under A₂ (PRA.under A₁ old)) prev)
  exact Triple.pack ⟨h.first,h.last,h.low,replaceBound len'.symmEq (.refl _) h.hx,
    replaceBound len'.symmEq (.refl _) h.hw,hy,(move h.wBound h.hw).symmEq.eqTrans h.roof,
    changeMem gr' h.left,changeMem gr' h.right⟩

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
