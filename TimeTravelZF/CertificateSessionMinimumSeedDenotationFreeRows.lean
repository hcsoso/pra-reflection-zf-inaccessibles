import TimeTravelZF.CertificateSessionMinimumSeedDenotationVarRows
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

def seven (d u v x j y q : Term n) : Fin 7 → Term n :=
  Fin.cases d (Fin.cases u (Fin.cases v (Fin.cases x (Fin.cases j (Fin.cases y (Fin.cases q Fin.elim0))))))

def freeRow (s : Scope Δ w g m u v) (lt : Proof Δ (lower (Descent.room m d) (.unary .succ x)))
    (ge : Proof Δ (.eq (.binary .sub d x) .zero)) : Row Δ w g (goal d u v (cons .zero x)) := by
  let q := quotedTerm (cons .zero x)
  let j := Term.binary .sub x d
  let y := cons .zero (.unary .succ (.unary .succ j))
  have h := offset lt ge
  have p := (SourceProgram.Checked.NumeralSum.correctRow s.ctx d j).cast
    (pairMove 1 (.refl _) (mapOne Target.numerals (withinFromSub ge)))
  have r := s.read j h
  have t := SourceProgram.Checked.Literal.variableRow (fromEnv s.ctx) x
  have hd := numeralOk (Δ := Δ) w d
  have hq := qOk (Δ := Δ) w x
  have hy : Proof Δ (expression w y) := variableOk (extendBound s.le (incBound (incBound h)))
  have ok : ∀ i, Proof Δ (expression w (seven (target d) u v (target x) (target j) y q i)) :=
    Fin.cases hd (Fin.cases s.hu (Fin.cases s.hv (Fin.cases (numeralOk w x)
      (Fin.cases (numeralOk w j) (Fin.cases hy (Fin.cases hq (fun k => Fin.elim0 k)))))))
  let L := freeLaw (n := 7) (Δ := []) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
  let V := directValid ok
  have f := Template.Standard.applyFixed V (fromEnv s.ctx) L
  have out := linkedOk hd s.hu s.hv (appOne Inaccessible.Induction.Transfer.Literal.program hy) hq
  have mid := arrowOk (Pattern.formProof V.valid (.eq (.var 6) (tagTerm 0 (.var 3)))) out
  have first := arrowOk (Pattern.formProof V.valid (.eq (Env.get (.var 2) (.var 4)) (.var 5))) mid
  refine Template.Row.cast ?_ (move (target d) u v (freeShift ge).symmEq (.refl q))
  exact ⟨_,applyRow s.ctx out (applyRow s.ctx mid (applyRow s.ctx first f.check p.check) r.check) t.check⟩

end TermLink

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation
