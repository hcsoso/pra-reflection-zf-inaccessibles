import TimeTravelZF.BoundaryTableNestedBankSpanSupply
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

def peel (h : Proof Δ (Internal.lower (plus a b) (plus a c))) :
    Proof Δ (Internal.lower b c) := by
  let d := Term.binary .sub (plus a b) (plus a c)
  have eq := (addAssoc (Δ := Δ) a c d).symmEq.eqTrans h
  exact fitOfGap ((cancelFirst a (plus c d)).symmEq.eqTrans
    ((mapTwo .sub eq (.refl a)).eqTrans (cancelFirst _ _)))

def preimage (k : Nat) (u y : Term n) := plus (.numeral k) (.binary .sub y (width k u))

def source (hy : Proof Δ (inBoard k (Merge.output k u b q) y))
    (le : Proof Δ (Internal.lower y (width k u))) :
    Proof Δ (.conj (inBoard k b (preimage k u y)) (.eq (Merge.image k u (preimage k u y)) y)) := by
  let c := Merge.count u
  let x := preimage k u y
  have hx : Proof Δ (Internal.lower x (.numeral k)) := fitOfGap (.refl _)
  have e : Proof Δ (.eq (plus c x) y) :=
    (addAssoc _ _ _).symmEq.eqTrans ((mapTwo .add
      ((addComm _ _).eqTrans (Permanent.widthEq _ _).symmEq) (.refl _)).eqTrans le)
  have len : Proof Δ (.eq (width k (Merge.output k u b q)) (plus c (width k b))) :=
    (Identity.len _ _ _ _).eqTrans ((Merge.total _ _ _ _).eqTrans
      ((mapTwo .add ((Permanent.widthEq _ _).eqTrans (addComm _ _)) (.refl _)).eqTrans
        ((addAssoc _ _ _).eqTrans (mapTwo .add (.refl _) (Permanent.widthEq _ _).symmEq))))
  exact .conjIntro (peel (replaceBound len ((mapOne .succ e.symmEq).eqTrans (addSucc _ _).symmEq) hy))
    ((shifted c hx).eqTrans e)

def previous (hx : Proof Δ (inBoard k b x)) (hy : Proof Δ (inBoard k u y))
    (same : Proof Δ (.eq (Identity.atDot k x b) (Identity.atDot k y u)))
    (hit : Proof Δ (marked k u y)) : Proof Δ (marked k b x) := by
  have e := Projection.related (Prefix.Check.dotsEq .zero _ _) (Prefix.Check.dotsEq .zero _ _)
    hx hy (Identity.intro hx hy same)
  exact .conjIntro hx (.conjIntro
    ((Proof.conjLeft e).eqTrans (.conjLeft (.conjRight hit)))
    ((Proof.conjRight e).eqTrans (.conjRight (.conjRight hit))))

def fromLeft (hx : Proof Δ (inBoard k u x)) (hit : Proof Δ (marked k (Merge.output k u b q) x)) :
    Proof Δ (marked k u x) :=
  previous hx (.conjLeft hit) (Identity.keep hx (fun raw => leftOrdinary _ _ raw)) hit

def fromRight (le : Proof Δ (Internal.lower y (width k u)))
    (hit : Proof Δ (marked k (Merge.output k u b q) y)) :
    Proof Δ (marked k b (preimage k u y)) := by
  have origin := source (Proof.conjLeft hit) le
  have hx := Proof.conjLeft origin
  exact previous hx (.conjLeft hit) ((Identity.copied u q hx).eqTrans
    (Identity.shiftedEq _ _ _ _ (.conjRight origin))) hit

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
