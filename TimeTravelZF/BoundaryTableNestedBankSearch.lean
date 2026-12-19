import TimeTravelZF.BoundaryTableNestedBankPreserve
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

/-- The search depends on the board alone. The historical label at
tick two is supplied by the independent tape lemma. -/
def marked (k : Nat) (b x : Term n) :=
  Formula.conj (inBoard k b x)
    (.conj (.eq (flagAt (view k b) x) .zero) (.eq (timeAt (view k b) x) two))

theorem substMarked {m : Nat} (σ : Fin n → Term m) (k : Nat) (b x : Term n) :
    (marked k b x).subst σ = marked k (b.subst σ) (x.subst σ) := by
  simp only [marked,inBoard,Internal.lower,width,Prefix.Check.view,Prefix.Check.paged,Prefix.Check.body,
    Prefix.Check.entries,mapped,indices,parts,controls,pair,flagAt,timeAt,Ledger.point,Travel.dots,
    Travel.stamp,Env.get,fst,snd,two,Term.numeral,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_zero]

def moveIndex (eq : Proof Δ (.eq y x)) (h : Proof Δ (marked k b x)) :
    Proof Δ (marked k b y) := by
  have e := Ledger.reflex (view k b) eq
  exact .conjIntro (replaceBound (.refl _) (mapOne .succ eq.symmEq) (.conjLeft h))
    (.conjIntro ((Proof.conjLeft e).eqTrans (.conjLeft (.conjRight h)))
      ((Proof.conjRight e).eqTrans (.conjRight (.conjRight h))))

def test (k : Nat) := Inputs.Test.code (marked k (.var 2) (.var 0) (n := 3))

def reflect (k : Nat) (i r b : Term n) :
    Inputs.Test.Reflects (Generate.triple i r b) (test k) (marked k b i) := by
  have free : QuantifierFree (marked k (.var 2) (.var 0) (n := 3)) :=
    .conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))
  have ok := Inputs.Test.correct (Generate.triple i r b) free
  rw [substMarked] at ok
  exact ok

def update (k : Nat) : Program 3 := ifOne (test k) (.proj 0) (.proj 1)
def scan (k : Nat) (b i : Term n) := Term.binary (.recNat (.zero 1) (update k)) i b
def point (k : Nat) (b : Term n) := scan k b (width k b)

def take (hit : Proof Δ (marked k b i)) :
    Proof Δ (.eq (scan k b (.unary .succ i)) i) :=
  (recStep i b _ _).eqTrans (Orient.selectYes ((reflect k i (scan k b i) b).give hit)
    (.equation (.proj 0 _)))

def skip (miss : Proof Δ (marked k b i).neg) :
    Proof Δ (.eq (scan k b (.unary .succ i)) (scan k b i)) := by
  have no : Proof Δ (Formula.eq (.app (test k) (Generate.triple i (scan k b i) b)) .one).neg :=
    .impIntro (.impElim (PRA.under _ miss) ((reflect _ _ _ _).take assumeEq))
  exact (recStep i b _ _).eqTrans (Orient.selectNo no (.equation (.proj 1 _)))

def continueScan (h : Proof Δ (marked k b (scan k b i))) :
    Proof Δ (marked k b (scan k b (.unary .succ i))) := by
  refine Orient.split (marked k b i) ?_ ?_
  · exact moveIndex (take (.logical (.premise .zero))) (.logical (.premise .zero))
  · exact moveIndex (skip (.logical (.premise .zero))) (PRA.under _ h)

def law (k : Nat) (b x j : Term n) :=
  Formula.imp (marked k b x) (marked k b (scan k b (plus (.unary .succ x) j)))

def longer (h : Proof Δ (law k b x j)) : Proof Δ (law k b x (.unary .succ j)) :=
  .impIntro (moveIndex (mapTwo (.recNat (.zero 1) (update k)) (addSucc _ _) (.refl b))
    (continueScan (.impElim (PRA.under _ h) (.logical (.premise .zero)))))

def distance (k : Nat) (b x j : Term n) : Proof Δ (law k b x j) := by
  let A := law k (rise b) (rise x) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
      (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))) ?_ ?_
    · simp only [A,law,Formula.instantiate,Formula.subst,substMarked,scan,plus,
        Term.subst_binary,Term.subst_unary,Term.subst,dropRise,Fin.cases_zero]
      have hit : Proof (marked k b x :: Δ) (marked k b x) := .logical (.premise .zero)
      exact .impIntro (moveIndex ((mapTwo (.recNat (.zero 1) (update k)) (addZero _) (.refl b)).eqTrans
        (take hit)) hit)
    · simp only [A,law,atSuccessor,Formula.subst,substMarked,scan,plus,
        Term.subst_binary,Term.subst_unary,Term.subst,stepRise,Fin.cases_zero]
      exact .impIntro (longer (.logical (.premise .zero)))
  simpa only [A,law,Formula.instantiate,Formula.subst,substMarked,scan,plus,
    Term.subst_binary,Term.subst_unary,Term.subst,dropRise,Fin.cases_zero] using Proof.allElim j all

def found (hit : Proof Δ (marked k b x)) : Proof Δ (marked k b (point k b)) :=
  moveIndex (mapTwo (.recNat (.zero 1) (update k)) (Proof.conjLeft hit).symmEq (.refl b))
    (.impElim (distance k b x _) hit)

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
