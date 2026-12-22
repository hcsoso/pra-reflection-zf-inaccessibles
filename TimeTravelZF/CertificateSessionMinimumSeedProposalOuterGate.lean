import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterDeliver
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

def condition (x y z : Term n) :=
  Term.ternary .ifZero (.binary .sub x y)
    (.ternary .ifZero (.binary .sub y x) z .zero) .zero
def test (q : Program 3) := Internal.gate current q (constNat 3 1)

def expand (q : Program 3) (σ : Fin 3 → Term n) :
    ArithmeticRow Δ (.eq (.app (test q) σ)
      (condition (σ 0) (.app q σ) (.app (constNat 3 1) σ))) := by
  have p : ArithmeticRow Δ (.eq (.app current σ) (σ 0)) := ⟨.equation (.proj 0 σ),fun _ _ => trivial⟩
  have r := ArithmeticRow.refl (Δ := Δ) (.app q σ)
  have z : ArithmeticRow Δ (.eq (.app (.zero 3) σ) .zero) := ⟨.equation (.zero σ),fun _ _ => trivial⟩
  exact .ternaryApp .ifZero (.binaryApp .sub p r) (.ternaryApp .ifZero
    (.binaryApp .sub r p) (.refl _) z) z

def check (x y z : Term n) := Formula.imp (.eq (condition x y z) .one) (.eq x y)

def law (x y z : Term n) : Proof [] (check x y z) := by
  have h : Proof [Formula.eq (condition x y z) .one] (.eq (condition x y z) .one) :=
    .logical (.premise .zero)
  have a := acceptZero h
  exact .impIntro (bothSubZero a.conjLeft (acceptZero a.conjRight).conjLeft)

def action {S : Slot 2} (gt : 3 < S.arity) (x y z : Term n) : Procedure S Δ (check x y z) := by
  let A : Formula 3 := check (.var 0) (.var 1) (.var 2)
  let σ := Safe.args3 x y z
  have b : Slot.formulaPeak A < 4 := by decide
  have r : Procedure S Δ (A.subst σ) := .fixed σ (law _ _ _) (Nat.lt_of_lt_of_le b gt)
  simp only [A,check,condition,Formula.subst,Term.subst_ternary,Term.subst_binary,
    Term.subst_zero,Term.subst_one,Term.subst] at r
  exact r

def rejectAt (q : Program 3) {S : Slot 2} (gt : 3 < S.arity) :
    Procedure S (m := 3) [] (.imp (Formula.eq (.var 0) (.app q Term.var)).neg
      (Formula.eq (.app (test q) Term.var) .one).neg) := by
  refine .impIntro (.impIntro (.impElim (.logical (.premise (.succ .zero))) ?_))
  exact (action gt _ _ _).impElim (Procedure.chainEq gt
    (Procedure.symm gt (.small gt (expand q _))) (.logical (.premise .zero)))

def differs (x a b c : Term n) := Assembly.neg (equals a (Safe.apply3 x a b c))
def given (x : Term n) :=
  PathCode.guard 3 (.numeral (program current)) x (.numeral (program (constNat 3 1)))

def rejectRule (ctx : Proof Γ (envOk w g)) (v : Proof Γ (symbolOk (.numeral 3) x))
    (ha : Proof Γ (expression w a)) (hb : Proof Γ (expression w b)) (hc : Proof Γ (expression w c)) :
    Row Γ w g (arrow (differs x a b c) (miss (given x) a b c)) := by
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
  let out := (rejectAt q gt).run ok valid (fromEnv ctx)
  have el := Slot.compiled.application (σ := Safe.args3 a b c) (v := Term.var) l (fun _ => .refl _)
  have er := Safe.align (a := a) (b := b) (c := c) gt h
  exact out.cast (Template.pairMove 3 (Template.pairMove 3 (Template.pairMove 1 (.refl _) el) (.refl _))
    (Template.pairMove 3 er (.refl _))).symmEq
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer