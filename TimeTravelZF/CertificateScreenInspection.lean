
import TimeTravelZF.CertificateScreenReceiver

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


def catalogFields : Fields := { z with test := ordinaryCode k P }

theorem ordinaryEval (ρ : Fin 2 → Nat) {q : Program 1}
    (r : Pattern.eval ρ (P.unary 0) = program q) :
    Pattern.eval ρ (ordinaryCode k P) = program (Mode.Screen.ordinary k q) :=
  GateCode.selectEq (Pattern.numeralEval _ _) (RootCode.gateEval ρ r) (Pattern.numeralEval _ _)

def ordinaryAgreement (room : ScreenRoom k (z.frame k P)) :
    Slot.compiled (z.frame k P) hypotheses (ordinaryCode k P)
      (Mode.Screen.ordinary k (z.rawAt k P)) := by
  have r : Slot.compiled (z.frame k P) hypotheses (RootCode.gate (P.unary 0)) (z.rawAt k P) := by
    unfold Slot.compiled
    rw [rawAtCode]
    exact .refl _
  exact selectUnary room.wide (fixed catalogTest room.catalog) r (fixed _ room.fallback)

def catalogValid (z : Fields) (k : Nat) (P : Ports) :
    Proof hypotheses (symbolOk .one (ordinaryCode k P)) := by
  let Q := (fullPorts k P).guarded
  have e := z.ordinaryAgreement k Q (z.screenRoom k (receiverPorts k P))
  have ok := (z.frame k Q).valid (z.guardedFrame k (fullPorts k P))
    (Mode.Screen.ordinary k (z.rawAt k Q))
  exact (mapTwo Symbol.valid e (.refl _)).eqTrans ok

def catalogAgreement :
    let w := z.catalogFields k P
    let Q := (fullPorts k P).guarded
    Slot.compiled (w.frame k Q) hypotheses (ordinaryCode k P) (w.ordinaryAtFrame k Q) := by
  let w := z.catalogFields k P
  let Q := (fullPorts k P).guarded
  change Proof hypotheses (.eq (ordinaryCode k P)
    (((w.bind k Q).slots k (frameWidth k)).code ((w.bind k Q).ordinaryChannel k (frameWidth k))))
  rw [Ports.ordinaryCode]
  exact (RootCode.yes _ _ (z.catalogValid k P)).symmEq

def catalogInspection (t : Term m) (σ : Pattern.Slots 2 m) :
    let w := z.catalogFields k P
    let Q := (fullPorts k P).guarded
    let S := w.frame k Q
    Proof hypotheses (.eq (S.form σ (prior (w.ordinaryAtFrame k Q) t))
      (S.form σ (prior (Mode.Screen.ordinary k (w.rawAt k Q)) t))) := by
  let w := z.catalogFields k P
  let Q := (fullPorts k P).guarded
  have room := w.roomForSites k (frameWidth k) Q (Nat.le_trans (fitsController k) (frameController k))
  have a := Slot.compiled.inspectSite room (z.catalogAgreement k P)
  have b := Slot.compiled.inspectSite room (w.ordinaryAgreement k Q
    (w.screenRoom k (receiverPorts k P)))
  have head := Proof.eqTrans (Proof.symmEq a) b
  exact Template.pairMove 1 (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode head (.refl _)))) (.refl _)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields