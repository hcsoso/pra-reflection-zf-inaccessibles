import TimeTravelZF.CertificateScreenCode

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

open Slot.compiled (siteInput siteIndex)
open Slot (termPeak)

def screenedJournal := z.augmented k (z.screenCode k P)

def screenValid (room : ScreenRoom k (z.frame k P)) (ok : (z.frame k P).Good hypotheses) :
    Proof hypotheses (symbolOk .one (z.screenCode k P)) := by
  have e := z.screenAgreement k P room
  exact (mapTwo Symbol.valid e (.refl _)).eqTrans ((z.frame k P).valid ok (z.screenAt k P))

def screenSites (room : ScreenRoom k (z.frame k P)) (ok : (z.frame k P).Good hypotheses) :
    (z.screenedJournal k P).Fact k ((z.frame k P).form (Layout.slotsFor k z.input)
      (oldSites (z.screenAt k P) (.var 10))) := by
  have h : requiredWidth ≤ frameWidth k := Nat.le_trans (fitsController k) (frameController k)
  have r : Slot.compiled (z.frame k P) hypotheses (RootCode.gate (z.screenCode k P))
      (z.screenAt k P) :=
    (RootCode.yes _ _ (z.screenValid k P room ok)).eqTrans (z.screenAgreement k P room)
  have R := z.roomForSites k (frameWidth k) P h
  have le := z.frameSize k P
  unfold requiredWidth at h
  apply (z.extraProof k (z.screenCode k P)).cast
  exact Slot.compiled.sites R (Layout.slotsFor k z.input) r (.var 10)
    (by change _ < (z.frame k P).arity; omega) (by change _ < (z.frame k P).arity; omega)

def screenedService (rest fallback : Program 3) (cmd : Program 2) : Dynamic.Session :=
  { z.service k P rest fallback cmd with
    site := z.screenAt k P, test := Mode.Screen.ordinary k (z.rawAt k P) }

def screenedExclusion (rest fallback : Program 3) (cmd : Program 2)
    {Γ : List (Formula n)} (a table u : Term n)
    (last : Procedure (z.frame k (P.sized k).guarded) Γ
      (Slot.finalRegister (z.screenedService k (P.sized k).guarded rest fallback cmd) a table u)) :
    Procedure (z.frame k (P.sized k).guarded) Γ
      ((z.screenedService k (P.sized k).guarded rest fallback cmd).unavailable u) :=
  Dynamic.Session.directUnavailable (D := z.screenedService k (P.sized k).guarded rest fallback cmd)
    (raw := z.rawAt k (P.sized k).guarded) (admission := z.siteAtFrame k (P.sized k).guarded)
    (z.sessionRoom k P) rfl a table u last

def guardedScreenSites :
    let R := ((reserveScreen P k).sized k).guarded
    (z.screenedJournal k R).Fact k ((z.frame k R).form (Layout.slotsFor k z.input)
      (oldSites (z.screenAt k R) (.var 10))) :=
  z.screenSites k _ (z.screenRoom k P) (z.guardedFrame k _)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields