import TimeTravelZF.CertificateSessionMinimumContextTicketPass
import TimeTravelZF.CertificateAdmissionChannels
import TimeTravelZF.CertificateSessionMinimumGateWire
import TimeTravelZF.CertificateSessionMinimumSeed

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Admission.Verify.Ticket
open Program Stopping Coding PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PhysicalLaunch.FirstIssues.LeastStep.TicketGate
open Template (Row pairMove)
open ClaimCode.Path.ArithmeticRead (directValid)
open ClaimCode.Path (fromEnv)
open Slot (compiled peak)
open Slot.compiled (fixed less)
variable {S : Slot 2} {Δ : List (Formula 2)} {a b w g r : Term 2} {p q : Program 1}
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

def picked (gt : 3 < S.arity) (left : compiled S Δ a p) (right : compiled S Δ b q) :
    compiled S Δ (GateCode.insert a b) (ifOne p (constNat 1 1) q) := by
  have one := fixed (slot := S) (Δ := Δ) (constNat 1 1)
    (Nat.lt_of_lt_of_le (by decide : peak (constNat 1 1) < 4) gt)
  have two := fixed (slot := S) (Δ := Δ) (constNat 1 2)
    (Nat.lt_of_lt_of_le (by decide : peak (constNat 1 2) < 4) gt)
  exact less gt left one right (less gt left two one right)

def extend (gt : 3 < S.arity) (ok : S.Good Δ)
    (left : compiled S Δ a p) (right : compiled S Δ b q)
    (ctx : Proof Δ (envOk w g)) (hr : Proof Δ (expression w r)) :
    Row Δ w g (arrow (yes b r) (yes (GateCode.insert a b) r)) := by
  have args : ∀ j, Proof Δ (expression w (assign r j)) :=
    fun j => Fin.cases hr (fun i => Fin.elim0 i) j
  have h : Procedure S [] (.imp (.eq (.unary q (.var (n := 1) 0)) .one)
      (.eq (.unary (ifOne p (constNat 1 1) q) (.var 0)) .one)) :=
    .impIntro (selectLater gt p (.logical (.premise .zero)))
  exact Row.cast (h.run ok (directValid args) (fromEnv ctx))
    (pairMove 3 (yesMove gt right r) (yesMove gt (picked gt left right) r)).symmEq

def includeHead (gt : 3 < S.arity) (ok : S.Good Δ)
    (left : compiled S Δ a p) (right : compiled S Δ b q)
    (ctx : Proof Δ (envOk w g)) (hr : Proof Δ (expression w r)) :
    Row Δ w g (arrow (yes a r) (yes (GateCode.insert a b) r)) := by
  have args : ∀ j, Proof Δ (expression w (assign r j)) :=
    fun j => Fin.cases hr (fun i => Fin.elim0 i) j
  have h : Procedure S [] (.imp (.eq (.unary p (.var (n := 1) 0)) .one)
      (.eq (.unary (ifOne p (constNat 1 1) q) (.var 0)) .one)) :=
    .impIntro (selectFirst gt q (.logical (.premise .zero)))
  exact Row.cast (h.run ok (directValid args) (fromEnv ctx))
    (pairMove 3 (yesMove gt left r) (yesMove gt (picked gt left right) r)).symmEq

def both (ctx : Proof Δ (envOk w g)) (hr : Proof Δ (expression w r))
    (ha : Proof Δ (symbolOk .one a)) (hb : Proof Δ (symbolOk .one b)) :
    Row Δ w g (arrow (yes a r) (yes (GateCode.insert a b) r)) ×
    Row Δ w g (arrow (yes b r) (yes (GateCode.insert a b) r)) := by
  let D := channels 4 a b
  have ok : D.Good Δ := fun _ => fixedSymbol (.zero 3)
  let u : Program D.arity := .proj ⟨0,show 0 < 4 by decide⟩
  have k : compiled D Δ b (Slot.unaryMark u) := by
    rw [compiled,Slot.markCode]
    exact (RootCode.yes _ _ hb).symmEq
  have l : compiled D Δ a (Slot.unaryMark (.zero D.arity)) := by
    rw [compiled,Slot.markCode]
    exact (RootCode.yes _ _ ha).symmEq
  exact ⟨includeHead (show 3 < 4 by decide) ok l k ctx hr, extend (show 3 < 4 by decide) ok l k ctx hr⟩

open MinimumFold (Search)
open SourceProgram.Checked
variable {u : Term 1} {x y c : Term 2}

def lookup (u : Term 1) (x c : Term 2) := (Search.legacy u).guarded.symbol x c
def testAt (u : Term 1) (x c : Term 2) := Term.binary (Search.legacy u).guarded.test x c

def expose (u : Term 1) (x y c : Term 2) :
    Proof Δ (.eq (lookup u (cons x y) c)
      (GateCode.insert (testAt u x c) (lookup u y c))) :=
  ((Search.legacy u).guarded.consEq x y c).eqTrans
    (Search.selectMap 1 (.refl _) (Search.legacyTake u x c) (.refl _))

def atCons (u : Term 1) (x y c : Term 2) (ctx : Proof Δ (envOk w g))
    (hr : Proof Δ (expression w r)) :
    Row Δ w g (arrow (yes (testAt u x c) r) (yes (lookup u (cons x y) c) r)) ×
    Row Δ w g (arrow (yes (lookup u y c) r) (yes (lookup u (cons x y) c) r)) := by
  have h := both ctx hr (Search.safeOk 1 (Search.legacy u).test x c) ((Search.legacy u).valid y c)
  have e := pairMove 1 (AllowanceRead.move (expose (Δ := Δ) u x y c).symmEq r) (.refl (truth r))
  exact ⟨h.1.cast (pairMove 3 (.refl _) e), h.2.cast (pairMove 3 (.refl _) e)⟩

end TimeTravelZF.Arithmetic.Certificate.Admission.Verify.Ticket
