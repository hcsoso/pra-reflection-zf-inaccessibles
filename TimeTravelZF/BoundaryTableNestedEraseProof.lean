import TimeTravelZF.BoundaryTableNestedEraseTest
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
variable {dst : Term n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Erase
open ProofTree.Move (form proofAt)
open ProofTree.Context (owner)
open Cert (details)

def transfer (ih : Proof Δ (below k N table p b s log bound c))
    (old : Proof Δ (tree k N table p b s log bound y f x c)) :
    Proof Δ (Parametric.valid ByTable.testAt N table s log y f x (run c)) := by
  have shape := Proof.conjLeft old
  have left := replaceBound shape.symmEq (.refl _) (leftSmaller _ _ _)
  have right := replaceBound shape.symmEq (.refl _) (rightSmaller _ _ _)
  have src := Parametric.read old
  have pairCase := Proof.conjLeft (Proof.conjRight src)
  have binders := Proof.conjRight (Proof.conjRight src)
  refine Parametric.changeCert (runEq old) (Parametric.make (.conjIntro (.conjLeft (Nested.take (.conjLeft src)))
    (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))))
  · let P := Formula.eq (hd f) (.numeral 9)
    have kids := Proof.impElim (PRA.under P pairCase) assumeEq
    exact .conjIntro (.conjLeft kids) (.conjIntro
      (earlier (PRA.under P ih) (PRA.under P left) (.conjLeft (.conjRight kids)))
      (earlier (PRA.under P ih) (PRA.under P right) (.conjRight (.conjRight kids))))
  · let P := Formula.eq (hd f) (.numeral 10)
    have kid := Proof.impElim (PRA.under P (Proof.conjLeft binders)) assumeEq
    exact .conjIntro (.conjLeft kid) (.conjIntro (.conjLeft (.conjRight kid))
      (earlier (PRA.under P ih) (PRA.under P left) (.conjRight (.conjRight kid))))
  · let P := Formula.eq (hd f) (.numeral 11)
    have kid := Proof.impElim (PRA.under P (Proof.conjRight binders)) assumeEq
    exact .conjIntro (.conjLeft kid) (earlier (PRA.under P ih) (PRA.under P left) (.conjRight kid))


def advance (ih : Proof Δ (below k N table p b s log bound i)) :
    Proof Δ (below k N table p b s log bound (.unary .succ i)) := by
  let P := tree k N table p b s log bound (owner i) (form i) (proofAt i) i
  have law : Proof Δ (claim k N table p b s log bound i) :=
    .impIntro (transfer (PRA.under P ih) (.logical (.premise .zero)))
  rw [← inst] at law
  exact (Inputs.yes ((testEq _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free k)).give law))).eqTrans ih

def all (k : Nat) (N table p b s log bound i : Term n) :
    Proof Δ (below k N table p b s log bound i) := by
  let e := params N table p b s log bound
  let A := Inputs.passes (test k) (.var 0) (rise e)
  have ok : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty (test k) e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = params (rise N) (rise table) (rise p) (rise b) (rise s) (rise log) (rise bound) := by
        simp only [e,params,ProofTree.config,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (advance (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i ok

def toTable (old : Proof Δ (tree k N table p b s log bound y f x c)) :
    Proof Δ (Parametric.valid ByTable.testAt N table s log y f x (run c)) :=
  earlier (all k N table p b s log bound (.unary .succ c)) (withinSelf _) old

end Erase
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
