import TimeTravelZF.BoundaryTableNestedBankSeed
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

def padding (i : Term n) (hit : Proof Δ (Travel.slot labels t x)) :
    Proof Δ (Travel.slot (blanks labels i) t x) := by
  let A := Travel.slot (blanks (rise labels) (.var 0)) (rise t) (rise x)
  have all : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Formula.instantiate,Travel.slot,blanks,Formula.subst,Term.subst_binary,
        Term.subst_unary,Term.subst,dropRise,Fin.cases_zero]
      exact replaceSlot (noBlanks _) hit
    · simp only [A,atSuccessor,Travel.slot,blanks,Formula.subst,Term.subst_binary,
        Term.subst_unary,Term.subst,stepRise,Fin.cases_zero]
      exact .impIntro (replaceSlot (addBlank _ _) (Travel.Birth.keep _ assumeEq))
  simpa only [A,Formula.instantiate,Travel.slot,blanks,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst,dropRise,Fin.cases_zero] using Proof.allElim i all

def rows (i : Term n) (hit : Proof Δ (Travel.slot labels t x)) :
    Proof Δ (Travel.slot (Prefix.table labels i) t x) := by
  let A := Travel.slot (Prefix.table (rise labels) (.var 0)) (rise t) (rise x)
  have all : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Formula.instantiate,Travel.slot,Prefix.table,Formula.subst,Term.subst_binary,
        Term.subst_unary,Term.subst,dropRise,Fin.cases_zero]
      exact replaceSlot (Prefix.empty _) hit
    · simp only [A,atSuccessor,Travel.slot,Prefix.table,Formula.subst,Term.subst_binary,
        Term.subst_unary,Term.subst,stepRise,Fin.cases_zero]
      exact .impIntro (replaceSlot (Prefix.append _ _) (Travel.Birth.old _ assumeEq))
  simpa only [A,Formula.instantiate,Travel.slot,Prefix.table,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst,dropRise,Fin.cases_zero] using Proof.allElim i all

def eitherSlot (z : Term n) (lhs : Proof Δ (Travel.slot p t x)) (rhs : Proof Δ (Travel.slot q t x)) :
    Proof Δ (Travel.slot (.ternary .ifZero z p q) t x) := by
  refine Orient.split (.eq z .zero) ?_ ?_
  · exact replaceSlot (selectZero _ _ assumeEq) (PRA.under _ lhs)
  · exact replaceSlot (selectLive _ _ (.logical (.premise .zero))) (PRA.under _ rhs)

def step (hit : Proof Δ (Travel.slot (tape k init emit decide g i) t x)) :
    Proof Δ (Travel.slot (tape k init emit decide g (.unary .succ i)) t x) :=
  replaceSlot (advanceTape (.refl _)) (eitherSlot _
    (eitherSlot _ (eitherSlot _ hit (eitherSlot _ (padKeep 1 hit) (padKeep 2 hit))) (rows _ hit))
    (eitherSlot _ (padKeep 2 (Travel.Birth.keep _ hit)) (padding _ hit)))

def permanent (k : Nat) (init : Program 1) (emit decide : Program 3) (a i : Term n) :
    Proof Δ (Travel.slot (tape k init emit decide (SourceBudget.input k a) i) two Ledger.bank) := by
  let g := SourceBudget.input k a
  let A := Travel.slot (tape k init emit decide (rise g) (.var 0)) two Ledger.bank
  have all : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Formula.instantiate,Travel.slot,tape,two,Ledger.bank,tagTerm,Formula.subst,
        Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.numeral,Term.subst,dropRise,Fin.cases_zero]
      exact firstTag k init emit decide a
    · simp only [A,atSuccessor,Travel.slot,tape,two,Ledger.bank,tagTerm,Formula.subst,
        Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.numeral,Term.subst,stepRise,Fin.cases_zero]
      exact .impIntro (step (k := k) (init := init) (emit := emit) (decide := decide)
        (g := rise g) (i := .var 0) (x := Ledger.bank) (t := two) assumeEq)
  simpa only [A,Formula.instantiate,Travel.slot,tape,two,Ledger.bank,tagTerm,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.numeral,Term.subst,dropRise,Fin.cases_zero] using
    Proof.allElim i all

def permanentInPRA (k : Nat) (init : Program 1) (emit decide : Program 3) :
    Proof (n := 0) [] (.all (.all (Travel.slot
      (tape k init emit decide (SourceBudget.input k (.var 1)) (.var 0)) two Ledger.bank))) :=
  .allIntro (.allIntro (permanent _ _ _ _ _ _))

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
