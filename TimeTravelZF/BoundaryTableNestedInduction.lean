import TimeTravelZF.BoundaryTableNestedLawCopy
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
namespace Right
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
variable {ar : Term n}

open Lowering
open ProofTree.Move (form proofAt)
open ProofTree.Context (owner)
open Cert (header pointer details)
open ProofTree.Path (pick gap useLeft useRight)

open Denials (rank)
open Path.Copy (L R)

def advanceTree (ih : Proof Δ (below k N table p b log bound v (Travel.fields a d pivot h z) c))
    (old : Proof Δ (archived k N table p b log bound y f x c))
    (paid : Proof Δ (Internal.lower (Merge.cap (Travel.fields a d pivot h z)) (required f))) :
    let q := Travel.fields a d pivot h z
    Proof Δ (ready k N table p (Merge.output k v b q) log bound v y f (run k v q c)) := by
  have shape := Proof.conjLeft old
  have left := replaceBound shape.symmEq (.refl _) (leftSmaller _ _ _)
  have right := replaceBound shape.symmEq (.refl _) (rightSmaller _ _ _)
  have ops := Proof.conjRight (Parametric.read old)
  refine oneStepInPRA a d pivot h z v old (roomAt old paid)
    (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))
  · let P := Formula.eq (hd f) (.numeral 9)
    have kids := Proof.conjRight (Proof.impElim (.conjLeft (PRA.under P ops)) assumeEq)
    have budget := rankBoth (f := f) assumeEq (PRA.under P paid)
    exact .conjIntro
      (earlier (PRA.under P ih) (PRA.under P left) (.conjLeft kids) (.conjLeft budget))
      (earlier (PRA.under P ih) (PRA.under P right) (.conjRight kids) (.conjRight budget))
  · let P := Formula.eq (hd f) (.numeral 10)
    have child := Proof.impElim (.conjLeft (.conjRight (PRA.under P ops))) assumeEq
    exact earlier (PRA.under P ih) (PRA.under P left) (.conjRight (.conjRight child))
      (rankUnder 0 assumeEq (PRA.under P paid))
  · let P := Formula.eq (hd f) (.numeral 11)
    have child := Proof.impElim (.conjRight (.conjRight (PRA.under P ops))) assumeEq
    exact earlier (PRA.under P ih) (PRA.under P left) (.conjRight child)
      (rankUnder 1 assumeEq (PRA.under P paid))

def advance (ih : Proof Δ (below k N table p b log bound v (Travel.fields a d pivot h z) i)) :
    Proof Δ (below k N table p b log bound v (Travel.fields a d pivot h z) (.unary .succ i)) := by
  let q := Travel.fields a d pivot h z
  let P := archived k N table p b log bound (owner i) (form i) (proofAt i) i
  let Q := Internal.lower (Merge.cap q) (required (form i))
  have src : Proof (P :: Δ) P := .logical (.premise .zero)
  have lawAt : Proof Δ (law k N table p b log bound v q i) :=
    .impIntro (.impIntro (advanceTree (PRA.under Q (PRA.under P ih)) (PRA.under Q src) assumeEq))
  rw [← inst] at lawAt
  exact (Inputs.yes ((checkEq _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free k)).give lawAt))).eqTrans ih

def all (k : Nat) (N table p b log bound v a d pivot h z i : Term n) :
    Proof Δ (below k N table p b log bound v (Travel.fields a d pivot h z) i) := by
  let e := params N table p b log bound v (Travel.fields a d pivot h z)
  let A := Inputs.passes (check k) (.var 0) (rise e)
  have ok : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty (check k) e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = params (rise N) (rise table) (rise p) (rise b) (rise log) (rise bound)
          (rise v) (Travel.fields (rise a) (rise d) (rise pivot) (rise h) (rise z)) := by
        simp only [e,params,ProofTree.config,Travel.fields,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (advance (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i ok

def copyTreeInPRA (v a d pivot h z : Term n)
    (old : Proof Δ (archived k N table p b log bound y f x c))
    (paid : Proof Δ (Internal.lower (Merge.cap (Travel.fields a d pivot h z)) (required f))) :
    let q := Travel.fields a d pivot h z
    Proof Δ (ready k N table p (Merge.output k v b q) log bound v y f (run k v q c)) :=
  earlier (all k N table p b log bound v a d pivot h z (.unary .succ c)) (withinSelf _) old paid

end Right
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
