import TimeTravelZF.BoundaryTableNestedBankRowKeep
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
open Prefix.Check (view)
open Ledger.Seal
def height (labels s y : Term n) := tl (Ledger.nameAt labels s y)

def property (k : Nat) (labels s y : Term n) :=
  let j := height labels s y
  Formula.imp (Ledger.tagged labels s y (Ledger.row j)) (valid k labels s y j)

def schema (k : Nat) : Formula 3 := property k (.var 0) (.var 1) (.var 2)
theorem free (k : Nat) : QuantifierFree (schema k) :=
  .imp (.conj (.eq _ _) (.eq _ _)) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))

def values (labels s y : Term n) : Fin 3 → Term n := Fin.cases labels (Fin.cases s (Fin.cases y Fin.elim0))
theorem inst (k : Nat) (labels s y : Term n) :
    (schema k).subst (values labels s y) = property k labels s y := by
  simp only [schema,property,height,Ledger.nameAt,valid,base,Internal.lower,plus,
    Ledger.Block.valid,Ledger.Block.config,Steps.valid,Steps.config,Inputs.passes,Inputs.bad,
    Ledger.tagged,Ledger.flagAt,Ledger.timeAt,Ledger.point,Travel.stamp,Travel.dots,Env.get,
    Ledger.row,Travel.slot,tagTerm,tl,pair,fst,snd,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_zero,numberSubst,Term.subst]
  all_goals rfl

def fields : Arguments 2 3 :=
  .cons (Program.leftCode.apply₁ (.proj 1)) (.cons (Program.rightCode.apply₁ (.proj 1)) (.cons (.proj 0) .nil))
def checker (k : Nat) : Program 2 := .comp (Inputs.Test.code (schema k)) fields
def allRows (k : Nat) (labels s : Term n) :=
  Inputs.passes (checker k) (Travel.Birth.count s) (pair labels s)

def equation (k : Nat) (labels s y : Term n) :
    Proof Δ (.eq (.binary (checker k) y (pair labels s))
      (.app (Inputs.Test.code (schema k)) (values labels s y))) := by
  let ts := Path.binaryArgs y (pair labels s)
  have e : Proof Δ (.eq (.app (.proj 1) ts) (pair labels s)) := .equation (.proj 1 ts)
  refine Proof.replaceArgs (f := Inputs.Test.code (schema k)) (xs := argumentTerms ts fields)
    (ys := values labels s y) (.equation (.comp _ fields ts)) ?_
  exact consEq (Path.Copy.L e) (consEq (Path.Copy.R e)
    (consEq (.equation (.proj 0 ts)) (fun j => Fin.elim0 j)))

def read (ok : Proof Δ (allRows k labels s)) (live : Proof Δ (validAt (Travel.Birth.count s) y)) :
    Proof Δ (property k labels s y) := by
  rw [← inst]
  exact (Inputs.Test.correct _ (free k)).take ((equation k labels s y).symmEq.eqTrans (Inputs.read ok live))

def build (f : ∀ {A : Formula n} {y : Term n}, Proof (A :: Δ) (validAt (Travel.Birth.count s) y) →
    Proof (A :: Δ) (property k labels s y)) : Proof Δ (allRows k labels s) := by
  let y := Inputs.witness (checker k) (Travel.Birth.count s) (pair labels s)
  have h := f (A := validAt (Travel.Birth.count s) y) (y := y) assumeEq
  rw [← inst] at h
  exact Inputs.certify (.impIntro ((equation k labels s y).eqTrans ((Inputs.Test.correct _ (free k)).give h)))

def changeHeight (eq : Proof Δ (.eq i j)) (h : Proof Δ (valid k labels s y i)) :
    Proof Δ (valid k labels s y j) := by
  have rest := Proof.conjRight h
  have both := Proof.conjRight rest
  exact pack ((mapTwo .add (.refl _) eq.symmEq).eqTrans (.conjLeft h)) (.conjLeft rest)
    ((mapTwo (Inputs.check Ledger.Block.test) (mapOne .succ eq.symmEq) (.refl _)).eqTrans (.conjLeft both))
    ((mapTwo (Inputs.check Steps.test) eq.symmEq (.refl _)).eqTrans (.conjRight both))

def obtainRow (ok : Proof Δ (allRows k labels s)) (live : Proof Δ (validAt (Travel.Birth.count s) y))
    (tag : Proof Δ (Ledger.tagged labels s y (Ledger.row j))) : Proof Δ (valid k labels s y j) := by
  have eq : Proof Δ (.eq (height labels s y) j) :=
    (Ledger.tailEqOf (Inputs.value (.conjRight tag))).eqTrans (Script.Scan.tailEq _ _)
  have raw := Proof.conjRight tag
  exact changeHeight eq (.impElim (read ok live) (.conjIntro (.conjLeft tag)
    (raw.eqTrans (mapOne .succ (mapTwo .nodeCode (.refl _) eq.symmEq)))))

/-- The subject certificate may point to a different copy. Use only
its live point and label, and read the path at the requested occurrence. -/
def fromSubject (ok : Proof Δ (allRows k labels s))
    (subject : Proof Δ (Ledger.Subject.valid labels s y x j)) :
    Proof Δ (valid k labels s y j) :=
  obtainRow ok (.conjLeft (.conjRight subject)) (Ledger.Subject.tag subject)

def choose (phys : Proof Δ (Ledger.Floyd.physical s))
    (diag : Travel.Agreement.ProofTree.Depth.Diagonal Δ s)
    (ok : Proof Δ (allRows k labels s))
    (subject : Proof Δ (Ledger.Subject.valid labels s y x j))
    (lt : Proof Δ (Internal.lower j (.unary .succ i))) :
    let v := path y j
    let z := tagTerm 1 (Depth.Row.retained i v)
    Proof Δ (.conj (Prefix.Check.membership labels s (Depth.Row.selected i v) y z)
      (.eq (Depth.Row.level z) i)) :=
  earlier phys diag (fromSubject ok subject) lt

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
