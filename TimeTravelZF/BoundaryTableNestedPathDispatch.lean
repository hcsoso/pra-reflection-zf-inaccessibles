import TimeTravelZF.BoundaryTableNestedPathChildren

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
variable (F : Frame k Δ H r d i N p s log key t v f x c h m y g)
    (old : Proof Δ (input k N p s log t v f x c h y g))
include F old

def specialize (ef : Proof Δ (.eq f a)) (eg : Proof Δ (.eq g b))
    (step : Frame k Δ H r d i N p s log key t v a x c h m y b →
      Proof Δ (input k N p s log t v a x c h y b) →
      Proof Δ (Parametric.valid (physicalTest k) N p s log v a x (output H d i r))) :
    Proof Δ (Parametric.valid (physicalTest k) N p s log v f x (output H d i r)) :=
  Parametric.relabel (.refl _) ef.symmEq (.refl _) (step (F.recode ef eg)
    (.conjIntro (.conjIntro (.conjLeft (.conjLeft old)) (recode ef eg (.conjRight (.conjLeft old))))
      (Parametric.relabel (.refl _) eg (.refl _) (.conjRight old))))

def dispatch : Proof Δ (Parametric.valid (physicalTest k) N p s log v f x (output H d i r)) := by
  have tag := tagEq (Proof.conjRight (Proof.conjLeft old))
  let A := Formula.eq (hd f) (.numeral 9)
  let B := Formula.eq (hd f) (.numeral 10)
  let C := Formula.eq (hd f) (.numeral 11)
  refine casesOf (P := A) (Q := A.neg) (.impIntro (.logical (.premise .zero))) ?_ ?_
  · have e : Proof (A :: Δ) A := assumeEq
    exact specialize (F.under _) (PRA.under _ old) (Cert.exposePair e)
      (Cert.exposePair ((PRA.under _ tag).eqTrans e)) atPair
  have f1 := F.under A.neg
  have o1 := PRA.under A.neg old
  have t1 := PRA.under A.neg tag
  refine casesOf (P := B) (Q := B.neg) (.impIntro (.logical (.premise .zero))) ?_ ?_
  · have e : Proof (B :: A.neg :: Δ) B := assumeEq
    exact specialize (f1.under _) (PRA.under _ o1) (Cert.Vault.Dynamic.reveal (j := 9) e)
      (Cert.Vault.Dynamic.reveal (j := 9) ((PRA.under _ t1).eqTrans e)) atObject
  have f2 := f1.under B.neg
  have o2 := PRA.under B.neg o1
  have t2 := PRA.under B.neg t1
  refine casesOf (P := C) (Q := C.neg) (.impIntro (.logical (.premise .zero))) ?_ ?_
  · have e : Proof (C :: B.neg :: A.neg :: Δ) C := assumeEq
    exact specialize (f2.under _) (PRA.under _ o2) (Cert.Vault.Dynamic.reveal (j := 10) e)
      (Cert.Vault.Dynamic.reveal (j := 10) ((PRA.under _ t2).eqTrans e)) atNumber
  exact atLeaf (f2.under _) (PRA.under _ o2)
    (.conjIntro (.logical (.premise (.succ (.succ .zero))))
      (.conjIntro (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))


end PhysicalReturn
end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
