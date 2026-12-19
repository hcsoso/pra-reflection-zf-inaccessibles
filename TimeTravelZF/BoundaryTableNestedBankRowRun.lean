import TimeTravelZF.BoundaryTableNestedBankRowPut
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
def rowLaw (k : Nat) (M p b labels x i : Term n) :=
  Formula.imp (.conj (inBoard k b x) (.conj (BankSeed.aligned labels p) (state k labels p b)))
    (state k (Prefix.tags labels i) (pagesAt k M p b x i) (boardAt k M p b x i))

def rowStart (k : Nat) (M p b labels x : Term n) :
    Proof Δ (rowLaw k M p b labels x .zero) := by
  let A := Formula.conj (inBoard k b x) (.conj (BankSeed.aligned labels p) (state k labels p b))
  have h : Proof (A :: Δ) A := .logical (.premise .zero)
  have out := readBack (firstOutput M p (Proof.conjLeft h))
  exact .impIntro (step (.conjRight (.conjRight h)) (.conjLeft h) (.conjLeft (.conjRight h))
    (addZero _) (Prefix.first labels) (leftField out) (rightField out))

def rowStep (ih : Proof Δ (rowLaw k M p b labels x i)) :
    Proof Δ (rowLaw k M p b labels x (.unary .succ i)) := by
  let A := Formula.conj (inBoard k b x) (.conj (BankSeed.aligned labels p) (state k labels p b))
  have h : Proof (A :: Δ) A := .logical (.premise .zero)
  have stage := success M p i (Proof.conjLeft h)
  have out := readBack (nextOutput stage)
  have eq := (addSucc (width k b) i).eqTrans (Proof.conjRight stage).symmEq
  exact .impIntro (step (.impElim (PRA.under A ih) h) (.conjLeft h) (.conjLeft (.conjRight h))
    eq (Prefix.append labels _) (leftField out) (rightField out))

theorem rowSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (M p b labels x i : Term n) :
    (rowLaw k M p b labels x i).subst σ =
      rowLaw k (M.subst σ) (p.subst σ) (b.subst σ) (labels.subst σ) (x.subst σ) (i.subst σ) := by
  simp only [rowLaw,Formula.subst,substState,inBoard,Internal.lower,Numerals.boardAt,Numerals.pagesAt,
    Numerals.output,Permanent.run,runBatch,Target.pair,Numerals.batchCode,width,pair,Prefix.tags,
    Prefix.table,BankSeed.aligned,Travel.slot,size,BankSeed.two,Ledger.bank,tagTerm,tl,fst,snd,
    Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_zero,Term.numeral]

def rowAll (k : Nat) (M p b labels x i : Term n) : Proof Δ (rowLaw k M p b labels x i) := by
  let A := rowLaw k (rise M) (rise p) (rise b) (rise labels) (rise x) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.eq _ _) (.conj (.conj (.eq _ _) (.eq _ _))
      (freeState _ _ _ _))) (freeState _ _ _ _)) ?_ ?_
    · simp only [A,Formula.instantiate,rowSubst,dropRise,Term.subst,Fin.cases_zero]
      exact rowStart _ _ _ _ _ _
    · simp only [A,atSuccessor,rowSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (rowStep (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,rowSubst,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i all

def rowInPRA (k : Nat) : Proof (n := 0) [] (.all (.all (.all (.all (.all (.all
    (rowLaw k (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))) := by
  repeat apply Proof.allIntro
  exact rowAll _ _ _ _ _ _ _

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
