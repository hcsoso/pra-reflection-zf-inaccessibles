import TimeTravelZF.BoundaryTableNestedRow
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

def ready (k : Nat) (N table p b log bound v y f c : Term n) :=
  archived k N table p b log bound (moved k v y) f (proofAt c) c

def branches (k : Nat) (N table p b log bound v y f x a b' : Term n) :=
  let good := ready k N table p b log bound v
  Formula.conj (.imp (.eq (hd f) (.numeral 9))
      (.conj (good y (lhs f) a) (good y (rhs f) b')))
    (.conj (.imp (.eq (hd f) (.numeral 10)) (good (Env.extended false y (lhs x)) (tl f) a))
      (.imp (.eq (hd f) (.numeral 11)) (good (Env.extended true y (lhs x)) (tl f) a)))

def partsOf {idx : Nat} (e : Proof Δ (.eq x (tagTerm idx (pair a b)))) :
    Proof Δ (.conj (.eq x (tagTerm idx (pair (lhs x) (rhs x))))
      (.conj (.eq (lhs x) a) (.eq (rhs x) b))) := by
  have t := (mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _)
  have L := Annotation.head t
  have R := Annotation.tail t
  exact .conjIntro (e.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .pairCode L.symmEq R.symmEq)))
    (.conjIntro L R)

def buildAt (a d pivot h z v i j : Term n)
    (old : Proof Δ (archived k N table p b log bound y f x c))
    (room : Proof Δ (charge (Travel.fields a d pivot h z) f c))
    (kids : Proof Δ (branches k N table p (Merge.output k v b (Travel.fields a d pivot h z))
      log bound v y f x i j)) :
    let q := Travel.fields a d pivot h z
    Proof Δ (archived k N table p (Merge.output k v b q) log bound (moved k v y) f
      (copiedValue k v f x (Cert.pointer c) i j)
      (assemble k v q f x y (Cert.pointer c) i j)) := by
  refine Parametric.make (.conjIntro (rowAt a d pivot h z v i j old room)
    (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))))
  · let P := Formula.eq (hd f) (.numeral 9)
    have tag : Proof (P :: Δ) P := assumeEq
    have body := Proof.impElim (.conjLeft (PRA.under P kids)) tag
    have child := Path.paired tag i j
    have parts := partsOf (pairedValue k v x (Cert.pointer c) i j tag)
    exact .conjIntro (.conjLeft parts) (.conjIntro
      (Parametric.changeCert (.conjLeft child) (Parametric.relabel (.refl _) (.refl _)
        (Proof.conjLeft (Proof.conjRight parts)).symmEq (.conjLeft body)))
      (Parametric.changeCert (.conjRight child) (Parametric.relabel (.refl _) (.refl _)
        (Proof.conjRight (Proof.conjRight parts)).symmEq (.conjRight body))))
  · let P := Formula.eq (hd f) (.numeral 10)
    have tag : Proof (P :: Δ) P := assumeEq
    have body := Proof.impElim (.conjLeft (.conjRight (PRA.under P kids))) tag
    have parts := partsOf (objectValue k v x (Cert.pointer c) i j tag)
    have e := Proof.conjLeft (Proof.conjRight parts)
    have src := Proof.impElim (.conjLeft (.conjRight (.conjRight (Parametric.read (PRA.under P old))))) tag
    have self := carryAgreement (archive k p) v a d pivot h z (Proof.conjLeft (Proof.conjRight src))
    have frameEq := (moveExt (Δ := P :: Δ) false k v y (lhs x)).eqTrans
      (mapTwo (extendFrame false) (.refl _) e.symmEq)
    exact .conjIntro (.conjLeft parts) (.conjIntro (Occurrence.transport e.symmEq e.symmEq self)
      (Parametric.changeCert (.conjLeft (Path.obj tag i j)) (Parametric.relabel frameEq (.refl _)
        (Proof.conjRight (Proof.conjRight parts)).symmEq body)))
  · let P := Formula.eq (hd f) (.numeral 11)
    have tag : Proof (P :: Δ) P := assumeEq
    have body := Proof.impElim (.conjRight (.conjRight (PRA.under P kids))) tag
    have parts := partsOf (numberValue k v x (Cert.pointer c) i j tag)
    have e := Proof.conjLeft (Proof.conjRight parts)
    have frameEq := (moveExt (Δ := P :: Δ) true k v y (lhs x)).eqTrans
      (mapTwo (extendFrame true) (.refl _) e.symmEq)
    exact .conjIntro (.conjLeft parts)
      (Parametric.changeCert (.conjLeft (Path.num tag i j)) (Parametric.relabel frameEq (.refl _)
        (Proof.conjRight (Proof.conjRight parts)).symmEq body))

def oneStepInPRA (a d pivot h z v : Term n)
    (old : Proof Δ (archived k N table p b log bound y f x c))
    (room : Proof Δ (charge (Travel.fields a d pivot h z) f c))
    (kids : Proof Δ (branches k N table p (Merge.output k v b (Travel.fields a d pivot h z))
      log bound v y f x (run k v (Travel.fields a d pivot h z) (lhs c))
      (run k v (Travel.fields a d pivot h z) (rhs c)))) :
    let q := Travel.fields a d pivot h z
    Proof Δ (ready k N table p (Merge.output k v b q) log bound v y f (run k v q c)) := by
  let q := Travel.fields a d pivot h z
  have ok := Parametric.changeCert (compute v q old)
    (buildAt a d pivot h z v _ _ old room kids)
  have head := (mapOne .leftCode (mapOne .pred (Proof.conjLeft ok))).eqTrans (headEq _ _)
  exact Parametric.relabel (.refl _) (.refl _) (Annotation.head (Annotation.tail head)).symmEq ok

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
