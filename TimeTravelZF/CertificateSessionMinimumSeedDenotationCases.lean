import TimeTravelZF.CertificateSessionMinimumSeedDenotationFreeRows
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

def byZero (t : Term n) (l : Row (.eq t .zero :: Δ) w g a)
    (r : Row (.eq t (.unary .succ (.unary .pred t)) :: Δ) w g a) :
    Row Δ w g a := by
  refine ⟨.ternary .ifZero t l.code r.code, casesOf (zeroCases t) ?_ ?_⟩
  · exact (mapOne (course Base.proofStep) (selectZero _ _ assumeEq)).eqTrans l.check
  · exact (mapOne (course Base.proofStep)
      ((mapThree .ifZero assumeEq (.refl _) (.refl _)).eqTrans (succBranch _ _ _))).eqTrans r.check

def variableRow (s : ∀ A, Scope (A :: Δ) w g m u v)
    (lt : Proof Δ (lower (Descent.room m d) (.unary .succ x))) :
    Row Δ w g (goal d u v (cons .zero x)) :=
  byZero (.binary .sub d x) (freeRow (s _) (PRA.under _ lt) assumeEq)
    (boundRow (s _) (a := .unary .pred (.binary .sub d x)) assumeEq)

end TermLink

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation
