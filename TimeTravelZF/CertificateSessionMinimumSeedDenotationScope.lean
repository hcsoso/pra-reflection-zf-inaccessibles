import TimeTravelZF.CertificateSessionMinimumSeedDenotationBinary
import TimeTravelZF.CertificateSessionMinimumSeedLinkCreditProjection
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDenotation
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
open Translation (split leftAt rightAt fromLeft fromRight fromTail fromDeeper)
open DenialCode (termP atomP formP)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b d m i : Term n}
set_option maxHeartbeats 1000000

open TreeScan.Library
open TreeScan.Library.Partial (protectSlot zeroSlot)
open TreeScan.Travel (fst snd)
open Inaccessible.Induction.Transfer
open Script.Scan TreeScan Lowering
open TreeScan.Travel.Inputs.Archive.Links.Cert.Vault.Special.Mixed (selectLive selectZero)
namespace TermLink
variable {u t p q r : Term n}

open Inaccessible.Induction
open Template (Row pairMove)
open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SourceProgram.Checked (quotedTerm normalized)
open SourceProgram.Checked.AllowanceRead (target)
variable {g : Term n}

open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open ClaimCode.Matching (numbers numbersOk)

theorem subLinked {k : Nat} (σ : Fin n → Term k) :
    (linked d u v a b).subst σ =
      linked (d.subst σ) (u.subst σ) (v.subst σ) (a.subst σ) (b.subst σ) := by
  change (equals (Translation.bin (program Partial.closeCode) a (SeedDenotation.pair d u))
    (Translation.bin (program Partial.closeCode) b (SeedDenotation.pair d v))).subst σ = _
  simp only [equals,SeedDenotation.pair,Translation.bin,appCode,cons,Term.subst_binary,Term.subst_one,
    Term.subst_zero,numberSubst]
  rfl

theorem subGoal {k : Nat} (σ : Fin n → Term k) :
    (goal d u v x).subst σ = goal (d.subst σ) (u.subst σ) (v.subst σ) (x.subst σ) := by
  simp only [goal,subLinked,SourceProgram.Checked.AllowanceRead.target,Walk.raised,arithmetic,quotedTerm,SourceProgram.Checked.run,
    SourceProgram.Checked.args0,zeroCode,appCode,cons,Term.subst_binary,Term.subst_unary,
    Term.subst_one,Term.subst_zero,numberSubst]

def rootScope (ctx : Proof Δ (envOk (size m) g)) (hu : Proof Δ (expression (size m) u)) :
    Scope Δ (size m) g m u (numbers (Uniform.Fields.Root.frame m)) := by
  have le : Proof Δ (lower (size m) (size m)) := withinOf (addZero _)
  exact ⟨ctx,hu,numbersOk (Uniform.Fields.Root.vectors ctx (m := m) le).conjLeft,le,
    fun _ h => Uniform.Fields.Root.read ctx le h⟩

end TermLink

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation
