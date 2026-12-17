import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealGeometryTest

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace Seal.GeometryKeep
variable {dst : Term n}
open Context (checks)
def step (D : Stay.Prefix s dst) (B : Geometry.Moves s dst) (E : Extends labels next) (ih : Proof Δ (below labels next N p s log dst c))
    (old : Proof Δ (valid N p s log y f x c)) (sync : Proof Δ (ready labels s c)) (ok : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (Geometry.ok next dst c) := by
  have shape := Proof.conjLeft old
  have left := replaceBound shape.symmEq (.refl _) (leftSmaller _ _ _)
  have right := replaceBound shape.symmEq (.refl _) (rightSmaller _ _ _)
  have src := Proof.conjRight (ProofTree.read old)
  have chk := TreeCheck.read old ok
  have branches := Proof.conjRight chk
  have new := Geometry.read old (Proof.conjRight sync)
  have sub := Proof.conjRight new
  have common := Proof.conjLeft sync
  refine (mapTwo (paramCourse Geometry.step) shape (.refl (pair next dst))).eqTrans
    (Geometry.make _ _ (.conjIntro
      (Geometry.stay D B E common (.conjLeft chk) (.conjLeft new))
      (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))))
  · let P := Formula.eq (hd f) (.numeral 9)
    have kids := Proof.conjRight (Proof.impElim (PRA.under P (Proof.conjLeft src)) assumeEq)
    have both := Proof.impElim (PRA.under P (Proof.conjLeft branches)) assumeEq
    have both₁ := Proof.impElim (PRA.under P (Proof.conjLeft sub)) assumeEq
    exact .conjIntro (earlier (PRA.under P ih) (PRA.under P left) (.conjLeft kids) (.conjIntro (PRA.under P common) (.conjLeft both₁)) (.conjLeft both))
      (earlier (PRA.under P ih) (PRA.under P right) (.conjRight kids) (.conjIntro (PRA.under P common) (.conjRight both₁)) (.conjRight both))
  · let P := Formula.eq (hd f) (.numeral 10)
    have kid := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight src))) assumeEq
    exact earlier (PRA.under P ih) (PRA.under P left) (.conjRight (.conjRight kid)) (.conjIntro (PRA.under P common)
      (.impElim (PRA.under P (.conjLeft (.conjRight sub))) assumeEq))
      (.impElim (PRA.under P (.conjLeft (.conjRight branches))) assumeEq)
  · let P := Formula.eq (hd f) (.numeral 11)
    have kid := Proof.impElim (PRA.under P (Proof.conjRight (Proof.conjRight src))) assumeEq
    exact earlier (PRA.under P ih) (PRA.under P left) (.conjRight kid) (.conjIntro (PRA.under P common)
      (.impElim (PRA.under P (.conjRight (.conjRight sub))) assumeEq))
      (.impElim (PRA.under P (.conjRight (.conjRight branches))) assumeEq)

def advance (D : Stay.Prefix s dst) (B : Geometry.Moves s dst) (E : Extends labels next) (ih : Proof Δ (below labels next N p s log dst i)) :
    Proof Δ (below labels next N p s log dst (.unary .succ i)) := by
  let P := sourceAt labels N p s log i
  have h := branchAssumption (Δ := Δ) P
  have law : Proof Δ (claim labels next N p s log dst i) :=
    .impIntro (step D B E (PRA.under P ih) (.conjLeft h) (.conjLeft (.conjRight h)) (.conjRight (.conjRight h)))
  rw [← inst] at law
  exact (Inputs.yes ((testEq _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give law))).eqTrans ih

variable (D : Stay.Prefix (rise s) (rise dst)) (E : Extends (rise labels) (rise next))
variable (B : Geometry.Moves (rise s) (rise dst))
include D E B

def all (i : Term n) : Proof Δ (below labels next N p s log dst i) := by
  let e := params labels next N p s log dst
  let A := Inputs.passes test (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty test e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = params (rise labels) (rise next) (rise N) (rise p) (rise s) (rise log) (rise dst) := by
        simp only [e,params,Transport.params,config,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (advance D B E (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def preserve (old : Proof Δ (valid N p s log y f x c)) (sync : Proof Δ (ready labels s c)) (ok : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (Geometry.ok next dst c) :=
  earlier (all D E B (.unary .succ c)) (withinSelf _) old sync ok


end Seal.GeometryKeep

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
