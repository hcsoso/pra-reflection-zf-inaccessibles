import TimeTravelZF.CertificateArchiveIndices
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan
open TreeScan.Travel.Agreement.ProofTree.Depth
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open Inputs.Archive Inputs.Archive.Links
open Inputs ProofTree
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Ledger
open Inaccessible.Induction
open NumericBridge.Tower (Site)
variable {n : Nat} {Δ : List (Formula n)} {G : Site n} {u f x c z a b t : Term n}
set_option maxHeartbeats 360000


open Template (Row)
open Path.ArithmeticRead (direct directValid)
open Path (unary fromEnv)
open SourceProgram (value valueOk)
variable {w g : Term n}

namespace Descent
variable {k : Nat} {r : Fin 6 → Term n}


open ArityProgram (formulaArity)
open Translation (split)

def eliminate {m : Nat} {σ : Pattern.Slots n m} {A B C : Formula m}
    (v : Template.Standard.Admissible Δ σ w) (ctx : Proof Δ (envOk w g))
    (law : Proof [] (.imp A (.imp B C))) (p : Row Δ w g (Pattern.form σ A))
    (q : Row Δ w g (Pattern.form σ B)) : Row Δ w g (Pattern.form σ C) := by
  have d := Template.Standard.applyFixed v (fromEnv ctx) law
  have e := applyRow ctx (Pattern.formProof v.valid (.imp B C)) d.check p.check
  exact ⟨_,applyRow ctx (Pattern.formProof v.valid C) e q.check⟩

def Ready.both (d : Ready Δ w g k r u f x c z (split (.numeral 2) a b))
    (h : Proof Δ (nonzeroTerm (.unary formulaArity (split (.numeral 2) a b)))) :
    Ready Δ w g k r u (first f) (first x) (first c) z a ×
    Ready Δ w g k r u (second f) (second x) (second c) z b := by
  let v := d.toValid.admit (valueOk (split (.numeral 2) a b) w) (valueOk a w) (valueOk b w)
  have out := eliminate v d.ctx (Laws.both k) (by rw [fixedInput]; exact d.found) (SourceProgram.Checked.andRow (fromEnv d.ctx) h)
  have l := Pattern.formProof v.valid (Laws.output k lhs (.var 12))
  have m := Pattern.formProof v.valid (Laws.output k rhs (.var 13))
  have left := leftRow d.ctx l out.check
  have right := rightRow d.ctx m out.check
  rw [fixedLeft] at left
  rw [fixedRight] at right
  exact (⟨d.toValid.left,d.ctx,⟨_,left⟩⟩,⟨d.toValid.right,d.ctx,⟨_,right⟩⟩)

def Ready.child (d : Ready Δ w g k r u f x c z (cons (.numeral 3) a))
    (h : Proof Δ (nonzeroTerm (.unary formulaArity (cons (.numeral 3) a)))) :
    Ready Δ w g k r (Matching.extend u (first x)) (tail f) (second x) (first c)
      (Matching.extend z (first x)) a := by
  let v := d.toValid.admit (valueOk (cons (.numeral 3) a) w) (valueOk a w) (valueOk a w)
  have out := eliminate v d.ctx (Laws.child k) (by rw [fixedInput]; exact d.found)
    (SourceProgram.Checked.exRow (fromEnv d.ctx) h)
  rw [fixedChild] at out
  exact ⟨d.toValid.opened,d.ctx,out⟩

end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive