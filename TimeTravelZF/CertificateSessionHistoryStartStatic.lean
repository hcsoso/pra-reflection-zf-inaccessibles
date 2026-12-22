import TimeTravelZF.CertificateSessionHistoryStartMenu
import TimeTravelZF.CertificateSessionHistoryStartMatrixLegacy
import TimeTravelZF.CertificateSessionHistoryStartTower

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template
open Template.Standard (Admissible Populated)
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded Dynamic
open Session.Final (lateIdle)
open TreeScan Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate
variable {m : Nat} {Δ : List (Formula 2)} {w : Term 2} {σ : Slots 2 m}
variable (slot : Slot 2) (D : Session) {G : Ambient Δ w}
set_option maxHeartbeats 500000

open ScanTable.FixedLookup.NumberGate.LiteralPass (remainingThree)
open ScanTable.Bridge (NodeFits LaunchFits sameNot threeEq)

open ScanTable.Bridge (source DirectFits sourceEq)
open ScanTable.FixedLookup (noSets directSets)
open ScanTable.FixedLookup.NumberGate (truthAt truthRule registeredTruth)
open ScanTable.FixedBook (full)

open ScanTable.FixedLookup (noSets directSets passSets restoreLaw fixedSites obligation)

open ScanTable.FixedLookup (numbersLaw finalSites remainingLaw reduceNumbers)

open ScanTable.FixedLookup (keysOf)
open ScanTable.FixedLookup.NumberGate (replyLaw fromReply)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Menu (Key)

open ScanTable.FixedLookup.NumberGate (truthAt truthRule registeredTruth sitesWidth Handler removeSites resolved)

open ScanTable.FixedLookup renaming result → remainderHit
open Inaccessible.Induction.Transfer
open ScanTable.FixedLookup (outerMiss)
open ScanTable.FixedLookup.NumberGate (off)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer (ruleAt)

open ScanTable.FixedLookup.NumberGate (Part menu)
open ScanTable.FixedLookup.NumberGate.LiteralPass (exclude)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Menu renaming gate → menuUnary

open Inaccessible.Induction.Transfer.Funded (Model)
open ScanTable.FixedLookup.MatrixTrace (FullBounds toLegacy)
open ScanTable.FixedLookup.NumberGate.LiteralPass (tableKey)
open Inaccessible.Theory.Compile.TowerReplay renaming rules → towerRules
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Read renaming subject → atNode, context → atContext
variable {l : Nat}

def rejectLegacy (M : Model) (k : Nat) (init : Program 1) (rest : Program 3)
    (A : Signed.Formula) (bound : A.arity ≤ l) (u : Term m) :=
  let gate := tableKey M k init rest A bound
  launchLaw (Volume.controller k A bound) u (.imp (off gate u)
    (TreeScan.provesAt (towerRules k.pred) (atNode u) (atContext u)).neg)

def proveLegacy (M : Model) (k : Nat) (init : Program 1) (rest : Program 3)
    (A : Signed.Formula) (bound : A.arity ≤ l) (cat : M.catalogue = Volume.bodies (Matrix.book A bound))
    (u : Term m) : Proof [] (rejectLegacy M k init rest A bound u) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_))))
  exact Frozen.Registers.noTower (T₀ := A) (ok := bound) M k init rest cat
    (.conjLeft (.logical (.premise (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

structure StaticRoom (i : Nat) (M : Model) (k : Nat) (init : Program 1) (rest : Program 3)
    (A : Signed.Formula) (bound : A.arity ≤ l) (t : Slot 2) : Prop where
  reader : ReaderFits i t
  tables : FullBounds A bound t
  legacy : formulaPeak (rejectLegacy M k init rest A bound (.var (n := i+2) 0)) < t.arity

def staticCapacity (i : Nat) (M : Model) (k : Nat) (init : Program 1) (rest : Program 3)
    (A : Signed.Formula) (bound : A.arity ≤ l) :
    Capacity (StaticRoom i M k init rest A bound) := by derive_capacity

def stopTable {t : Slot 2} (M : Model) (k : Nat) (init : Program 1) (rest : Program 3)
    (A : Signed.Formula) (bound : A.arity ≤ l) (cat : M.catalogue = Volume.bodies (Matrix.book A bound))
    (cap : StaticRoom m M k init rest A bound t) :
    Procedure t [] (launchLaw (Volume.controller k A bound) (.var (n := m+2) 0)
      (off (tableKey M k init rest A bound) (.var 0)).neg) := by
  let u : Term (m+2) := .var 0
  let q := Volume.controller k A bound
  let Γ := [off (tableKey M k init rest A bound) u,remainingThree q u,truthAt u,noSets u,source q u]
  have row : Procedure t Γ ((rejectLegacy M k init rest A bound u).subst Term.var) :=
    .fixed Term.var (proveLegacy M k init rest A bound cat u) cap.legacy
  rw [Formula.subst_var] at row
  have src : Procedure t Γ (source q u) := .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
  have sets : Procedure t Γ (noSets u) := .logical (.premise (.succ (.succ (.succ .zero))))
  have truth : Procedure t Γ (truthAt u) := .logical (.premise (.succ (.succ .zero)))
  have three : Procedure t Γ (remainingThree q u) := .logical (.premise (.succ .zero))
  have miss : Procedure t Γ (off (tableKey M k init rest A bound) u) := .logical (.premise .zero)
  have blocked := ((((row.impElim src).impElim sets).impElim truth).impElim three).impElim miss
  exact .impIntro (.impIntro (.impIntro (.impIntro (.impIntro
    (blocked.impElim (toLegacy M k init rest bound cat cap.tables src sets truth three miss))))))

def startStatic (room : Session.SessionRoom D.k slot) (cap : StallRoom D.k m slot)
    {raw admission : Program 1} (gate : D.site = Mode.Screen.site D.k raw admission)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m) (t : Slot 2) (good : t.Good Δ)
    (M : Model) (init : Program 1) (rest : Program 3)
    (A : Signed.Formula) (bound : A.arity ≤ l) (cat : M.catalogue = Volume.bodies (Matrix.book A bound))
    (fit : StaticRoom m M D.k init rest A bound t)
    (scanner : Proof Δ (.eq (slot.code D.scanner) (t.code (Volume.controller D.k A bound))))
    (miss : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      ((slot.stalledScope D ok v G B x y z).tail 0)
      (t.form (extend (extend σ)) (off (tableKey M D.k init rest A bound) (.var 0)))) :
    let H := slot.trialScope D ok v G B x y z
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
        (H.up.tail 0))
      (slot.form (extend (extend σ))
        (lateIdle D (rise (rise x)) (rise (rise y)) (.var 0)).neg) := by
  have positive := slot.stallRead D room cap gate ok v G B x y z t good fit.reader
    (Volume.controller D.k A bound) scanner (stopTable M D.k init rest A bound cat fit)
  exact slot.launchAfterStall D ok v G B x y z (HistoryRow.apply positive miss)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
