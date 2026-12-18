import TimeTravelZF.BoundaryTableNestedPathAlign

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Path
open PairRange

namespace Retain

namespace PhysicalReturn
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested renaming test → physicalTest
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Restore (relation)
open ObjectWalk
open Depth.Ledger.Floyd (boardClosed)
variable {k : Nat} {key H out : Term n}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Restore

def alignedTree (k : Nat) (N p s log y f x c : Term n) :=
  TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.tree k N (fst p) (fst (snd p)) (snd (snd p)) s (fst log) (snd log) y f x c

def unpacked (p log : Term n) :
    Proof Δ (.eq (ProofTree.config N (pair (fst p) (pair (fst (snd p)) (snd (snd p)))) s
      (pair (fst log) (snd log))) (ProofTree.config N p s log)) :=
  mapTwo .pairCode (.refl _) (mapTwo .pairCode
    ((mapTwo .pairCode (.refl _) (allPairs (snd p))).eqTrans (allPairs p))
    (mapTwo .pairCode (.refl _) (allPairs log)))

def unpackTree (old : Proof Δ (Parametric.valid (physicalTest k) N p s log y f x c)) :
    Proof Δ (alignedTree k N p s log y f x c) :=
  .conjIntro (.conjLeft old)
    ((mapTwo (paramCourse (Parametric.step (physicalTest k))) (.refl _) (unpacked _ _)).eqTrans (.conjRight old))

def restoreTreeAt (old : Proof Δ (alignedTree k N p s log y f x c)) :
    Proof Δ (Parametric.valid (physicalTest k) N p s log y f x c) :=
  .conjIntro (.conjLeft old)
    ((mapTwo (paramCourse (Parametric.step (physicalTest k))) (.refl _) (unpacked _ _).symmEq).eqTrans
      (.conjRight old))

def replaceHead (eq : Proof Δ (.eq x w))
    (old : Proof Δ (alignedTree k N p s log y f w (node (header f w y z) a b))) :
    Proof Δ (Parametric.valid (physicalTest k) N p s log y f x (node (header f x y z) a b)) := by
  have e := mapTwo .nodeCode (mapTwo .pairCode (Proof.refl f)
    (mapTwo .pairCode eq (Proof.refl (pair y z)))) (Proof.refl (pair a b))
  exact Parametric.changeCert e
    (Parametric.relabel (.refl _) (.refl _) eq.symmEq (restoreTreeAt old))

open TimeTravelZF.Inaccessible.Deduction.Permanent
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy

def sameRow {table bound : Term n} (eq : Proof Δ (Context.equalEnv v y))
    (old : Proof Δ (Inputs.row (physicalTest k)
      (Nested.config N table p b s log bound y (Env.obj y)) f x z)) :
    Proof Δ (Inputs.row (physicalTest k) (Nested.config N table p b s log bound v (Env.obj v)) f x z) := by
  have src := Nested.take old
  exact Nested.give (.conjIntro (ByTable.give (.impIntro
    (ByTable.callerEnv (PRA.under _ eq)
      (.impElim (PRA.under _ (ByTable.take (.conjLeft src))) assumeEq)))) (.conjRight src))

def terminalTree (old : Proof Δ (input k N p s log t v f x c h y g))
    (stop : Proof Δ (Cert.terminalTag f)) :
    Proof Δ (Parametric.valid (physicalTest k) N p s log v f x
      (node (header f x v (pointer c)) .zero .zero)) := by
  have rel := Proof.conjLeft old
  have data : Proof Δ (Inputs.row (physicalTest k)
      (Nested.config N (fst p) (fst (snd p)) (snd (snd p)) s (fst log) (snd log) v (Env.obj v))
      f x (pointer c)) := by
    refine casesOf (P := matchAt s y v g f) (Q := sameAt y v g f) rel ?_ ?_
    · have h : Proof (matchAt s y v g f :: Δ) (matchAt s y v g f) := .logical (.premise .zero)
      exact TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Restore.row (.conjLeft h) (.conjRight h)
        (Parametric.active (unpackTree (PRA.under _ (.conjRight old))))
    · have h : Proof (sameAt y v g f :: Δ) (sameAt y v g f) := .logical (.premise .zero)
      exact sameRow (.conjRight h) (Parametric.active (unpackTree
        (Parametric.relabel (.refl _) (.conjLeft h) (.refl _) (PRA.under _ (.conjRight old)))))
  exact restoreTreeAt (Parametric.make (.conjIntro data
    (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft stop)) assumeEq)))
      (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft (Proof.conjRight stop))) assumeEq)))
        (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjRight (Proof.conjRight stop))) assumeEq)))))))

end PhysicalReturn
end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
