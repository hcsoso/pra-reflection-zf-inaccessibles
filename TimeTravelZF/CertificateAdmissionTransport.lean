import TimeTravelZF.CertificateAdmissionAgreement

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Admission.Verify
open Program Stopping Coding PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open TreeScan.Travel.Inputs
open TreeScan.Travel.Funding (required)
open Archive.Links (sourceF)
open Parameter.Gates
open Template (Row)
variable {n : Nat} {Γ : List (Formula n)} {S : Slot 2}
variable {p q : Program 1} {t x y z : Term n}
set_option maxHeartbeats 1200000

open Template (pairMove)
open SourceProgram.Checked.AllowanceRead (call)
open SourceProgram.Checked.NumeralOrder (bound)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Slot (compiled peak)
variable {Δ : List (Formula 2)} {a b c w g r u : Term 2}
def assign (r : Term 2) : Fin 1 → Term 2 := Fin.cases r Fin.elim0
def atRow (r : Term 2) := direct (assign r)
def read (r : Term 2) (t : Term 1) := Pattern.expr (assign r) t
def truth (r : Term 2) := read r .one
def yes (a r : Term 2) := equals (call a r) (truth r)

def addMove (gt : 3 < S.arity) (f : Program 2) (lt : peak f < 4)
    {x y : Term 1} (l : Proof Δ (.eq a (S.expr (assign r) x)))
    (v : Proof Δ (.eq b (S.expr (assign r) y))) :
    Proof Δ (.eq (Translation.bin (program f) a b)
      (S.expr (assign r) (.binary f x y))) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (S.unaffected f (Nat.lt_of_lt_of_le lt gt))
      (mapTwo .nodeCode l (mapTwo .nodeCode v (.refl _)))))

def appMove (k : compiled S Δ a p) (r : Term 2) :
    Proof Δ (.eq (call a r) (S.expr (assign r) (.unary p (.var 0)))) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode k (.refl _)))

def capMove (h : Room S) (k : compiled S Δ a p) (r : Term 2) :
    Proof Δ (.eq (bound (call a r) (read r amount)) (S.form (atRow r) (ceiling p (.var 0)))) := by
  have l := appMove k r
  have v := S.staticTerm (Δ := Δ) (assign r) amount h.dollar
  have d := addMove h.wide .sub (by decide) l v
  exact pairMove 1 (addMove h.wide .add (by decide) v d) l

def yesMove (gt : 3 < S.arity) (k : compiled S Δ a p) (r : Term 2) :
    Proof Δ (.eq (yes a r) (S.form (atRow r) (.eq (.unary p (.var 0)) .one))) :=
  pairMove 1 (appMove k r) (S.staticTerm (assign r) .one (Nat.lt_of_lt_of_le
    (by decide : Slot.termPeak (.one (n := 1)) < 4) gt))

def lateAt (r : Term 2) := Pattern.form (atRow r) (Frozen.late (.var 0))
def tested (r : Term 2) := yes (litP Frozen.arithmeticTest) r
def rule (a b r : Term 2) := arrow (lateAt r) (arrow (tested r)
  (arrow (bound (call b r) (read r amount)) (yes (gateAt a b) r)))

def ruleMove (h : Room S) (k : compiled S Δ b p) (l : compiled S Δ a q) (r : Term 2) :
    Proof Δ (.eq (rule a b r) (S.form (atRow r) (admitLaw q p (.var 0)))) :=
  pairMove 3 (S.staticForm _ _ h.lateForm)
    (pairMove 3 (yesMove h.wide (Slot.compiled.fixed _ h.price) r)
      (pairMove 3 (capMove h k r) (yesMove h.wide (acceptCode h k l) r)))

def compile (h : Room S) (ok : S.Good Δ) (k : compiled S Δ b p) (l : compiled S Δ a q)
    (ctx : Proof Δ (envOk w g)) (hr : Proof Δ (expression w r)) : Row Δ w g (rule a b r) := by
  have args : ∀ j, Proof Δ (expression w (assign r j)) :=
    fun j => Fin.cases hr (fun i => Fin.elim0 i) j
  let d := (admit (Γ := []) h.wide q p (.var (n := 1) 0)).run ok (directValid args) (fromEnv ctx)
  exact Row.cast d (ruleMove h k l r).symmEq

end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
