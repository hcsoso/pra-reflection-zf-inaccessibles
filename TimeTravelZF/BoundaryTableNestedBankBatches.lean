import TimeTravelZF.BoundaryTableNestedBankBoard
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

theorem substPresent {m : Nat} (σ : Fin n → Term m) (k : Nat) (b : Term n) :
    (present k b).subst σ = present k (b.subst σ) := by
  simp only [present,substMarked,point,scan,width,Term.subst_binary,Term.subst_unary]

theorem free (k : Nat) (b : Term n) : QuantifierFree (present k b) :=
  .conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))

def insert (M p c x : Term n) (old : Proof Δ (present k b)) :
    Proof Δ (present k (Numerals.put k M p b c x)) :=
  birth M p c (level k b x) .zero (.binary (Machine.insertEdges k) b x) old

def roof (M p c i : Term n) (old : Proof Δ (present k b)) :
    Proof Δ (present k (afterBirth k M p b c (roofLabel k b i))) :=
  birth M p c i .one (.binary (Machine.upperEdges k) b i) old

def issued (cfg : Header n) (x : Term n) (old : Proof Δ (present k src.board)) :
    Proof Δ (present k (Insertion.issue k cfg src x).board) :=
  roof _ _ _ _ (roof _ _ _ _ (insert _ _ _ x (charge old)))

def rowLaw (k : Nat) (M p b x i : Term n) :=
  Formula.imp (.conj (inBoard k b x) (present k b)) (present k (Numerals.boardAt k M p b x i))

def rowStart (k : Nat) (M p b x : Term n) : Proof Δ (rowLaw k M p b x .zero) := by
  have h : Proof ((.conj (inBoard k b x) (present k b)) :: Δ) (.conj (inBoard k b x) (present k b)) := .logical (.premise .zero)
  have hx := Proof.conjLeft h
  exact .impIntro (change (rightField (readBack (firstOutput M p hx))) (insert _ _ _ _ (.conjRight h)))

def rowStep (ih : Proof Δ (rowLaw k M p b x i)) :
    Proof Δ (rowLaw k M p b x (.unary .succ i)) := by
  have h : Proof ((.conj (inBoard k b x) (present k b)) :: Δ) (.conj (inBoard k b x) (present k b)) := .logical (.premise .zero)
  have hx := Proof.conjLeft h
  exact .impIntro (change (rightField (readBack (nextOutput (success M p i hx)))) (insert _ _ _ _ (.impElim (PRA.under _ ih) h)))

theorem rowSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (M p b x i : Term n) :
    (rowLaw k M p b x i).subst σ =
      rowLaw k (M.subst σ) (p.subst σ) (b.subst σ) (x.subst σ) (i.subst σ) := by
  simp only [rowLaw,Formula.subst,substPresent,inBoard,Internal.lower,Numerals.boardAt,Numerals.output,Permanent.run,runBatch,Target.pair,Numerals.batchCode,width,pair,
    tl,snd,Term.subst_binary,Term.subst_ternary,Term.subst_unary]

def rowAll (k : Nat) (M p b x i : Term n) : Proof Δ (rowLaw k M p b x i) := by
  let A := rowLaw k (rise M) (rise p) (rise b) (rise x) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.eq _ _) (free _ _)) (free _ _)) ?_ ?_
    · simp only [A,Formula.instantiate,rowSubst,dropRise,Term.subst,Fin.cases_zero]
      exact rowStart k M p b x
    · simp only [A,atSuccessor,rowSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (rowStep (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,rowSubst,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i all

def roofLaw (k : Nat) (M p b i : Term n) :=
  Formula.imp (present k b) (present k (Series.Dynamic.boardAt k M p b i))

def roofStart (k : Nat) (M p b : Term n) : Proof Δ (roofLaw k M p b .zero) := by
  have h : Proof ((present k b) :: Δ) (present k b) := .logical (.premise .zero)
  exact .impIntro (change (Series.Dynamic.initialBoard k M p b) (roof _ _ _ _ h))

def roofStep (ih : Proof Δ (roofLaw k M p b i)) :
    Proof Δ (roofLaw k M p b (.unary .succ i)) := by
  have h : Proof ((present k b) :: Δ) (present k b) := .logical (.premise .zero)
  exact .impIntro (change (Series.Dynamic.nextBoard k M p b i) (roof _ _ _ _ (.impElim (PRA.under _ ih) h)))

theorem roofSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (M p b i : Term n) :
    (roofLaw k M p b i).subst σ =
      roofLaw k (M.subst σ) (p.subst σ) (b.subst σ) (i.subst σ) := by
  simp only [roofLaw,Formula.subst,substPresent,Series.Dynamic.boardAt,Series.Dynamic.output,Permanent.run,runBatch,Target.pair,Series.Dynamic.batchCode,pair,
    tl,snd,Term.subst_binary,Term.subst_unary]

def roofAll (k : Nat) (M p b i : Term n) : Proof Δ (roofLaw k M p b i) := by
  let A := roofLaw k (rise M) (rise p) (rise b) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (free _ _) (free _ _)) ?_ ?_
    · simp only [A,Formula.instantiate,roofSubst,dropRise,Term.subst,Fin.cases_zero]
      exact roofStart k M p b
    · simp only [A,atSuccessor,roofSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (roofStep (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,roofSubst,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i all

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
