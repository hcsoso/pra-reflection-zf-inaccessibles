import TimeTravelZF.CertificateModeAddress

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

/-- Channel 2 carries the final inspection program. Channel 3 retains
the raw catalogue program so a proof can reason about both. -/
def rawAt :=
  let Q := z.bind k P
  let S := z.frame k P
  Slot.unaryMark (.proj (⟨2, Nat.lt_trans (by decide) (Q.room k (frameWidth k)).wide⟩ : Fin S.arity))

theorem rawAtCode :
    (z.frame k P).code (z.rawAt k P) = RootCode.gate (P.unary 0) :=
  Slot.markCode _ _

def switchedCode := GateCode.threeArgs (fixedP .ifZero) (fixedP Mode.flag)
  (fixedP (legacyGate Mode.baseline k)) (RootCode.gate (P.unary 0))

theorem switchedEval (ρ : Fin 2 → Nat) {q : Program 1}
    (h : Pattern.eval ρ (P.unary 0) = program q) :
    Pattern.eval ρ (switchedCode k P) = program (Mode.choose k q) :=
  GateCode.threeArgsEq (Pattern.numeralEval _ _) (Pattern.numeralEval _ _)
    (Pattern.numeralEval _ _) (RootCode.gateEval ρ h)

def switched : Fields := {z with test := switchedCode k P}

def switchedAgreement :
    Slot.compiled (z.frame k P) hypotheses (switchedCode k P) (Mode.choose k (z.rawAt k P)) := by
  let S := z.frame k P
  have gt := ((z.bind k P).room k (frameWidth k)).wide
  have budget : switchWidth k ≤ S.arity :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (frameHeader k) (z.frameSize k P))
  have r : Slot.compiled S hypotheses (RootCode.gate (P.unary 0)) (z.rawAt k P) := by
    unfold Slot.compiled S
    rw [rawAtCode]
    exact .refl _
  exact three gt
    (fixed .ifZero (Nat.lt_of_lt_of_le (by decide : Slot.peak .ifZero < 4) gt))
    (fixed Mode.flag (Nat.le_trans (Nat.le_max_left _ _) budget))
    (fixed (legacyGate Mode.baseline k) (Nat.le_trans (Nat.le_max_right _ _) budget)) r

def switchedOk : Proof hypotheses (symbolOk .one (switchedCode k P)) := by
  have e := z.switchedAgreement k P.guarded
  have ok := (z.frame k P.guarded).valid (z.guardedFrame k P)
    (Mode.choose k (z.rawAt k P.guarded))
  exact (mapTwo Symbol.valid e (.refl _)).eqTrans ok

def ordinaryAtFrame := (z.bind k P).ordinaryChannel k (frameWidth k)

def protectedAgreement :
    let w := z.switched k P
    let S := w.frame k P.guarded
    Slot.compiled S hypotheses (switchedCode k P) (w.ordinaryAtFrame k P.guarded) := by
  let w := z.switched k P
  change Proof hypotheses (.eq (switchedCode k P)
    (((w.bind k P.guarded).slots k (frameWidth k)).code
      ((w.bind k P.guarded).ordinaryChannel k (frameWidth k))))
  rw [Ports.ordinaryCode]
  exact (RootCode.yes _ _ (z.switchedOk k P)).symmEq

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
