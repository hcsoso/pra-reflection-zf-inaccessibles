import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterSource
import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteCompile
import TimeTravelZF.CertificateSessionMinimumSeedScannerEither
import TimeTravelZF.CertificateSessionMinimumSeedSwitchLoop
import TimeTravelZF.CertificateSessionMinimumSeedScannerGenerator
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel.Agreement hiding project
open Uniform.Fields.SeedScanner
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open MinimumFold.Pack (Expressible)
open MinimumFold.Pack.ContextCode
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130
open TreeScan.Travel (size cat catNil)
open CompileTerm.Checked.Cursor (post state subState preNil atTail atHead splitPost atEnd)
variable {i t : Term n}
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {e p q r u v : Term n}
open TreeScan.Travel (fst snd pair)
open MinimumFold.Pack (bind)
open PathFold.Packed
open Loop (X I)
open TreeScan.Travel.Inputs
open TreeScan.Travel (Law catCons)
open Scan.MP
open Stopping
open Uniform.Fields.SeedScanner.Quote (Link)
open SourceProgram.Checked.AllowanceRead (target)
open Safe (apply3)

namespace Positive
open Safe (hit)
def accept (x y : Term n) (σ : Fin 3 → Term n) :=
  Formula.imp (.eq y x) (.eq (condition x y (.app (constNat 3 1) σ)) .one)

def introAt (x y : Term n) (σ : Fin 3 → Term n) : Proof [] (accept x y σ) := by
  let Δ := [Formula.eq y x]
  have e : Proof Δ (.eq y x) := .logical (.premise .zero)
  have a := (mapTwo .sub (.refl x) e).eqTrans (diffSelf _)
  have b := (mapTwo .sub e (.refl x)).eqTrans (diffSelf _)
  have c := constantAt (Δ := Δ) 1 σ
  have d := (mapThree .ifZero b c (.refl .zero)).eqTrans (zeroBranch _ _)
  exact .impIntro ((mapThree .ifZero a d (.refl .zero)).eqTrans (zeroBranch _ _))

def introRule {Δ : List (Formula 3)} {S : Slot 2} (gt : 3 < S.arity) (q : Program 3) :
    Procedure S (m := 3) Δ (accept (.var 0) (.app q Term.var) Term.var) := by
  let σ := fun i : Fin 3 => Term.var (n := 5) i.succ.succ
  let A := accept (.var 0) (.var 1) σ
  let τ : Fin 5 → Term 3 := Fin.cases (.var 0) (Fin.cases (.app q Term.var) Term.var)
  have b : Slot.formulaPeak A < 4 := by decide
  have r : Procedure S Δ (A.subst τ) := .fixed τ (introAt _ _ _) (Nat.lt_of_lt_of_le b gt)
  simp only [A,accept,condition,Formula.subst,Term.subst_ternary,Term.subst_binary,
    Term.subst_zero,Term.subst_one,Term.subst,σ,τ,Fin.cases_succ,Fin.cases_zero] at r
  exact r

def acceptAt (q : Program 3) {S : Slot 2} (gt : 3 < S.arity) :
    Procedure S (m := 3) [] (.imp (.eq (.app q Term.var) (.var 0))
      (.eq (.app (test q) Term.var) .one)) := by
  exact .impIntro (Procedure.chainEq gt (.small gt (expand q _))
    ((introRule gt q).impElim (.logical (.premise .zero))))

def acceptRule (ctx : Proof Γ (envOk w g)) (v : Proof Γ (symbolOk (.numeral 3) x))
    (ha : Proof Γ (expression w a)) (hb : Proof Γ (expression w b)) (hc : Proof Γ (expression w c)) :
    Row Γ w g (arrow (equals (apply3 x a b c) a) (hit (given x) a b c)) := by
  let S := Safe.choiceSlot x x
  have ok : S.Good Γ := fun | 0 => v | _+1 => v
  have room : Plain S := capacity.fits _ (Nat.le_refl _)
  have gt := room.scan.wide
  let q := Slot.marker S.arity
  have l : S.compiled Γ x q := by unfold Slot.compiled q; rw [Slot.replaceMarker]; exact .refl _
  have h := LaunchCode.guard room (.fixed current (Nat.lt_trans (by decide : Slot.peak current < 3) gt))
    l (.fixed _ room.top)
  have valid := directValid (xs := Safe.args3 a b c)
    (Fin.cases ha (Fin.cases hb (Fin.cases hc (fun j => Fin.elim0 j))))
  let out := (acceptAt q gt).run ok valid (fromEnv ctx)
  have el := Slot.compiled.application (σ := Safe.args3 a b c) (v := Term.var) l (fun _ => .refl _)
  have er := Safe.align (a := a) (b := b) (c := c) gt h
  exact out.cast (Template.pairMove 3 (Template.pairMove 1 el (.refl _)) er).symmEq

end Positive
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer