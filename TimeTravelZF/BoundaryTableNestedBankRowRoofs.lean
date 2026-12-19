import TimeTravelZF.BoundaryTableNestedBankRowControls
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

namespace RowAnchor

def blank (N c i f e : Term n) (old : Proof Δ (state k labels p b)) :
    Proof Δ (state k (Travel.snoc labels .zero) (savedPage p b) (afterBirth k N p b c (tag i f e))) :=
  appendState old (fun eq => .absurd (.impElim (nodeLive _ _) eq.symmEq))

def safe (N c x y : Term n) (old : Proof Δ (state k labels p b)) :
    Proof Δ (state k (Travel.snoc labels (safeLabel y)) (savedPage p b) (Numerals.put k N p b c x)) := by
  refine appendState old ?_
  intro A B C j eq
  refine Orient.split (.eq y .zero) ?_ ?_
  · have h := selectZero .zero (tagTerm 1 (tl y)) (Δ := Formula.eq y .zero :: C :: B :: A :: Δ)
      (x := y) assumeEq
    exact .absurd (.impElim (nodeLive _ _) ((PRA.under _ eq.symmEq).eqTrans h))
  · have h := selectLive .zero (tagTerm 1 (tl y)) (Δ := nonzeroTerm y :: C :: B :: A :: Δ)
      (x := y) (.logical (.premise .zero))
    have same := h.symmEq.eqTrans (PRA.under _ eq)
    exact .absurd (.impElim (Anchor.distinct 1 3 (by decide))
      ((headEq _ _).symmEq.eqTrans ((Ledger.headEqOf same).eqTrans (headEq _ _))))

def issued (cfg : Header n) (x y : Term n) (old : Proof Δ (state k labels src.log src.board)) :
    Proof Δ (state k (padLabels (Travel.snoc labels (safeLabel y)) 2)
      (Insertion.issue k cfg src x).log (Insertion.issue k cfg src x).board) :=
  blank _ _ _ _ _ (blank _ _ _ _ _ (safe _ _ x y (debitState old)))

def roofLaw (k : Nat) (M p b labels i : Term n) :=
  Formula.imp (state k labels p b) (state k (Labels.blanks labels (.unary .succ i)) (Series.Dynamic.pagesAt k M p b i) (Series.Dynamic.boardAt k M p b i))

def roofStart (k : Nat) (M p b labels : Term n) : Proof Δ (roofLaw k M p b labels .zero) := by
  have h : Proof ((state k labels p b) :: Δ) (state k labels p b) := .logical (.premise .zero)
  exact .impIntro (replace ((Labels.addBlank _ _).eqTrans
    (mapTwo Arithmetic.Program.Batch.extend (.refl _) (Labels.noBlanks _))) (Series.Dynamic.initialPages k M p b) (Series.Dynamic.initialBoard k M p b) (blank _ _ _ _ _ h))

def roofAdvance (ih : Proof Δ (roofLaw k M p b labels i)) :
    Proof Δ (roofLaw k M p b labels (.unary .succ i)) := by
  have h : Proof ((state k labels p b) :: Δ) (state k labels p b) := .logical (.premise .zero)
  exact .impIntro (replace (Labels.addBlank _ _) (Series.Dynamic.nextPages k M p b i) (Series.Dynamic.nextBoard k M p b i) (blank _ _ _ _ _ (.impElim (PRA.under _ ih) h)))

theorem roofSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (M p b labels i : Term n) :
    (roofLaw k M p b labels i).subst σ =
      roofLaw k (M.subst σ) (p.subst σ) (b.subst σ) (labels.subst σ) (i.subst σ) := by
  simp only [roofLaw,Labels.blanks,Formula.subst,substState,Series.Dynamic.boardAt,Series.Dynamic.pagesAt,Series.Dynamic.output,Permanent.run,runBatch,Target.pair,Series.Dynamic.batchCode,pair,
    tl,fst,snd,Term.subst_binary,Term.subst_unary]

def roofAll (k : Nat) (M p b labels i : Term n) : Proof Δ (roofLaw k M p b labels i) := by
  let A := roofLaw k (rise M) (rise p) (rise b) (rise labels) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (freeState _ _ _ _) (freeState _ _ _ _)) ?_ ?_
    · simp only [A,Formula.instantiate,roofSubst,dropRise,Term.subst,Fin.cases_zero]
      exact roofStart k M p b labels
    · simp only [A,atSuccessor,roofSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (roofAdvance (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,roofSubst,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i all


end RowAnchor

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
