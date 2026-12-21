import TimeTravelZF.CertificateSessionDisabledTrial

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports formulaPeak)
open FamilyCode (ready grade moving physical pages checks)
open Inaccessible.Induction.Provenance
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable (z : Fields) (k : Nat) (P : Ports)


open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Restart.Cutoff.Guarded
variable {m n j : Nat}
set_option maxHeartbeats 4000000
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open Template (HistoryRow)
open ScannerCode (fixedP)
open Slot.compiled (three fixed)


open Mode.Screen
open Slot.compiled (less)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger

structure ScreenRoom (k : Nat) (S : Slot 2) : Prop where
  wide : 3 < S.arity
  catalog : Slot.peak catalogTest < S.arity
  numerical : Slot.peak numericalTest < S.arity
  fallback : Slot.peak (legacyGate Mode.baseline k) < S.arity

def screenCapacity (k : Nat) : Capacity (ScreenRoom k) := by derive_capacity

def reserveScreen (P : Ports) (k : Nat) : Ports :=
  { P with minimumArity := max P.minimumArity (screenCapacity k).width }

theorem screenRoom :
    ScreenRoom k (z.frame k ((reserveScreen P k).sized k).guarded) := by
  apply (screenCapacity k).fits
  have a := Nat.le_max_right P.minimumArity (screenCapacity k).width
  have b := Nat.le_trans a (Nat.le_max_left _ (Dynamic.Session.sessionCapacity k).width)
  exact Nat.le_trans b (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))

def selectUnary {S : Slot 2} {f g h : Program 1} {x y t : Term 2} (gt : 3 < S.arity)
    (r : Slot.compiled S hypotheses x f) (s : Slot.compiled S hypotheses y g)
    (u : Slot.compiled S hypotheses t h) :
    Slot.compiled S hypotheses (GateCode.select 1 x y t) (ifOne f g h) :=
  less gt r (fixed (constNat 1 1) (Nat.lt_of_lt_of_le (by decide : Slot.peak (constNat 1 1) < 4) gt))
    u (less gt r (fixed (constNat 1 2) (Nat.lt_of_lt_of_le
      (by decide : Slot.peak (constNat 1 2) < 4) gt)) s u)

def ordinaryCode := GateCode.select 1 (fixedP catalogTest) (RootCode.gate (P.unary 0))
  (fixedP (legacyGate Mode.baseline k))

def screenCode := GateCode.select 1 (fixedP numericalTest) (RootCode.gate z.admission)
  (ordinaryCode k P)

theorem screenEval (ρ : Fin 2 → Nat) {q p : Program 1}
    (r : Pattern.eval ρ (P.unary 0) = program q)
    (a : Pattern.eval ρ z.admission = program p) :
    Pattern.eval ρ (z.screenCode k P) = program (Mode.Screen.site k q p) :=
  GateCode.selectEq (Pattern.numeralEval _ _) (RootCode.gateEval ρ a)
    (GateCode.selectEq (Pattern.numeralEval _ _) (RootCode.gateEval ρ r) (Pattern.numeralEval _ _))

def screenAt := Mode.Screen.site k (z.rawAt k P) (z.siteAtFrame k P)

def screenAgreement (room : ScreenRoom k (z.frame k P)) :
    Slot.compiled (z.frame k P) hypotheses (z.screenCode k P) (z.screenAt k P) := by
  let S := z.frame k P
  have r : Slot.compiled S hypotheses (RootCode.gate (P.unary 0)) (z.rawAt k P) := by
    unfold Slot.compiled S
    rw [rawAtCode]
    exact .refl _
  have a : Slot.compiled S hypotheses (RootCode.gate z.admission) (z.siteAtFrame k P) := by
    unfold Slot.compiled S frame siteAtFrame
    rw [Ports.siteCode]
    exact .refl _
  exact selectUnary room.wide (fixed numericalTest room.numerical) a
    (selectUnary room.wide (fixed catalogTest room.catalog) r (fixed _ room.fallback))

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields