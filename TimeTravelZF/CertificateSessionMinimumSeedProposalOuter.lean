import TimeTravelZF.CertificateSessionMinimumSeedProposalEngine
import TimeTravelZF.CertificateSessionMinimumSeedScannerEither
import TimeTravelZF.CertificateSessionMinimumSeedSwitchLoop
import TimeTravelZF.CertificateSessionMinimumSeedScannerCursor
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
open MinimumFold.Pack.ContextCode (Batch Loop)
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130

open Safe (hit choiceSlot args3 align)
def miss (x a b c : Term n) := Assembly.neg (hit x a b c)

def reject (p q : Program 3) {S : Slot 2} (gt : 3 < S.arity) :
    Procedure S (m := 3) [] (.imp (Formula.eq (.app p Term.var) .one).neg
      (.imp (Formula.eq (.app q Term.var) .one).neg
        (Formula.eq (.app (TreeScan.eitherP p q) Term.var) .one).neg)) := by
  refine .impIntro (.impIntro (.impIntro ?_))
  let A := Formula.eq (.app p (Term.var (n := 3))) .one
  let B := Formula.eq (.app q (Term.var (n := 3))) .one
  let C := Formula.eq (.app (eitherP p q) (Term.var (n := 3))) .one
  have h : Procedure S [C,B.neg,A.neg] C := .logical (.premise .zero)
  have e := Procedure.chainEq gt (Procedure.symm gt (.small gt (Safe.mix p q _))) h
  exact .impElim (.logical (.premise (.succ (.succ .zero))))
    (((switchAt gt _ _).conjRight.impElim e).impElim (.logical (.premise (.succ .zero))))

def rule (ctx : Proof Γ (envOk w g))
    (u : Proof Γ (symbolOk (.numeral 3) x)) (v : Proof Γ (symbolOk (.numeral 3) y))
    (ha : Proof Γ (expression w a)) (hb : Proof Γ (expression w b)) (hc : Proof Γ (expression w c)) :
    Row Γ w g (arrow (miss x a b c) (arrow (miss y a b c) (miss (PathCode.either 3 x y) a b c))) := by
  let S := choiceSlot x y
  have ok : S.Good Γ := fun | 0 => u | _+1 => v
  have room : Plain S := capacity.fits _ (Nat.le_refl _)
  have gt := room.scan.wide
  let i : Fin S.arity := ⟨0,Nat.lt_trans (by decide : 0 < 3) gt⟩
  let p := Slot.marker S.arity
  let q := S.auxiliary i
  have l : S.compiled Γ x p := by unfold Slot.compiled p; rw [Slot.replaceMarker]; exact .refl _
  have r : S.compiled Γ y q := by unfold Slot.compiled q; rw [Slot.replaceAuxiliary]; exact .refl _
  have valid := directValid (xs := args3 a b c)
    (Fin.cases ha (Fin.cases hb (Fin.cases hc (fun j => Fin.elim0 j))))
  let out := (reject p q gt).run ok valid (fromEnv ctx)
  have el := align (a := a) (b := b) (c := c) gt l
  have er := align (a := a) (b := b) (c := c) gt r
  have et := align (a := a) (b := b) (c := c) gt (LaunchCode.either room l r)
  exact out.cast (Template.pairMove 3 (Template.pairMove 3 el (.refl _))
    (Template.pairMove 3 (Template.pairMove 3 er (.refl _)) (Template.pairMove 3 et (.refl _)))).symmEq

def empty (ctx : Proof Γ (envOk w g))
    (ha : Proof Γ (expression w a)) (hb : Proof Γ (expression w b)) (hc : Proof Γ (expression w c)) :
    Row Γ w g (miss (.numeral (program (.zero 3))) a b c) := by
  have law : Proof [] (Formula.eq (.app (.zero 3) Term.var) .one).neg :=
    .impIntro ((Proof.succNotZero .zero).impElim
      (Proof.eqTrans (Proof.symmEq (.logical (.premise .zero))) (.equation (.zero _))))
  have valid := directValid (xs := args3 a b c)
    (Fin.cases ha (Fin.cases hb (Fin.cases hc (fun j => Fin.elim0 j))))
  exact Template.Standard.applyFixed valid (fromEnv ctx) law
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer