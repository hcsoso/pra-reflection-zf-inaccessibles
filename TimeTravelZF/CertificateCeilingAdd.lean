import TimeTravelZF.CertificatePositiveBinder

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

open SourceProgram.Checked.NumeralOrder (boundOk leftMove)
open ClaimCode.Matching (headArgs)
open Slot.compiled (two fixed)
namespace Ceiling

def plus (a b : Term 2) := Fuel.binary (program .add) a b

def plusOk (ha : Proof Δ (symbolOk .one a)) (hb : Proof Δ (symbolOk .one b)) :
    Proof Δ (symbolOk .one (plus a b)) := Fuel.twoOk .add ha hb

def sum (a b r : Term 2) := Translation.bin (program .add) (call a r) (call b r)

def sumLaw (gt : 3 < S.arity) (p q : Program 1) (t : Term 1) :
    Procedure S [] (.eq (.unary (add.apply₂ p q) t) (.binary .add (.unary p t) (.unary q t))) := by
  let σ : Fin 1 → Term 1 := Fin.cases t Fin.elim0
  exact .small gt (.binaryApp .add (.refl (.app p σ)) (.refl (.app q σ)))

def sumRow (gt : 3 < S.arity) (ok : S.Good Δ) (ctx : Proof Δ (envOk w g))
    (hr : Proof Δ (expression w r)) (k : compiled S Δ a p) (l : compiled S Δ b q) :
    Row Δ w g (equals (call (plus a b) r) (sum a b r)) := by
  have args : ∀ j, Proof Δ (expression w (assign r j)) :=
    fun j => Fin.cases hr (fun i => Fin.elim0 i) j
  have code : compiled S Δ (plus a b) (add.apply₂ p q) :=
    two gt (fixed .add (Nat.lt_of_lt_of_le (by decide : peak .add < 4) gt)) k l
  let h := (sumLaw gt p q (.var 0)).run ok (directValid args) (fromEnv ctx)
  exact Row.cast h (pairMove 1 (appMove code r)
    (addMove gt .add (by decide) (appMove k r) (appMove l r))).symmEq

def addition (ctx : Proof Δ (envOk w g)) (hr : Proof Δ (expression w r))
    (ha : Proof Δ (symbolOk .one a)) (hb : Proof Δ (symbolOk .one b)) :
    Row Δ w g (equals (call (plus a b) r) (sum a b r)) := by
  let D := channels 4 a b
  have ok : D.Good Δ := fun _ => fixedSymbol (.zero 3)
  let u : Program D.arity := .proj ⟨0,(by decide : 0 < 4)⟩
  have k : compiled D Δ b (Slot.unaryMark u) := by
    rw [compiled,Slot.markCode]
    exact (RootCode.yes _ _ hb).symmEq
  have l : compiled D Δ a (Slot.unaryMark (.zero D.arity)) := by
    rw [compiled,Slot.markCode]
    exact (RootCode.yes _ _ ha).symmEq
  exact sumRow (by decide : 3 < 4) ok ctx hr l k

end Ceiling
end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
