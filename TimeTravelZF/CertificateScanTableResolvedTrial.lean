import TimeTravelZF.CertificateScanTableGateResolved

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly Walk
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template
open Template.Standard (Stable Admissible Populated)
open HistoryInduction (Language Family member more instanceFor)
variable {m : Nat} {Δ : List (Formula 2)} {w g a : Term 2} {σ : Slots 2 m}
variable {L : Language}
variable (slot : Slot 2)

open Inaccessible.Induction.Provenance
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
variable {G : Ambient Δ w}


open Restart.Cutoff.Guarded


open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → prefixTest
open Inaccessible.Induction.Transfer.Funded (Model Packed.input Packed.fuel)
open Inaccessible.Induction.Countdown renaming lifted → upR
open TreeScan.Travel
set_option maxHeartbeats 300000

open Dynamic
variable (D : Session)

open TreeScan Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate




open Dynamic.Session.BookRead (Room residual excludeAt)

open ScanTable.FixedBook (Requirements reduction reductionProof)

open ScanTable.Bridge (DirectFits source remaining)
open ScanTable.FixedBook (full)

open ScanTable.FixedLookup (noSets directSets passSets restoreLaw fixedSites obligation)

open ScanTable.FixedLookup (numbersLaw finalSites remainingLaw reduceNumbers)

open ScanTable.FixedLookup (keysOf)
open ScanTable.FixedLookup.NumberGate (replyLaw fromReply)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Menu (Key)

open ScanTable.FixedLookup.NumberGate (truthAt truthRule registeredTruth sitesWidth Handler removeSites resolved)

def truthFacts (gt : 3 < slot.arity) (cap : formulaPeak (truthRule D.k Term.var) < slot.arity)
    (B : Formula m) (x y z : Term m) :
    Procedure slot (lastContext D B x y z) (truthAt (.var 0)) := by
  have fin := slot.readFinal D gt (rise x) (rise y)
    (Ξ := lastContext D B x y z) (.logical (.premise .zero))
  exact registeredTruth D (rise (rise x)) (rise (rise y)) (.var 0) gt cap fin.conjLeft

def resolvedTrial (room : Session.SessionRoom D.k slot) (space : ScanTable.Space slot)
    {raw admission : Program 1} (gate : D.site = Mode.Screen.site D.k raw admission)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m) (t : Slot 2) (good : t.Good Δ)
    (req : ScanTable.FixedLookup.Room t) (r b : Program 3)
    (hs : DirectFits slot (registerNode (.var (n := m+2) 0)) (registerContext (.var 0)))
    (ht : DirectFits t (registerNode (.var (n := m+2) 0)) (registerContext (.var 0)))
    (e : Proof Δ (.eq (slot.code D.scanner) (t.code (full r b))))
    (bs : formulaPeak (noSets (.var (n := m+2) 0)) < slot.arity)
    (bt : formulaPeak (noSets (.var (n := m+2) 0)) < t.arity)
    (cap : formulaPeak (restoreLaw fixedSites (.var (n := 1) 0)) < t.arity)
    (nc : formulaPeak (numbersLaw finalSites (.var (n := 1) 0)) < t.arity)
    (p : Program 2) (rows : List Key) (sub : keysOf finalSites ⊆ rows)
    (paths : Handler p) (sc : sitesWidth < t.arity)
    (tc : formulaPeak (truthRule D.k Term.var) < slot.arity)
    (ts : formulaPeak (truthAt (.var (n := m+2) 0)) < slot.arity)
    (tt : formulaPeak (truthAt (.var (n := m+2) 0)) < t.arity) :
    let H := slot.trialScope D ok v G B x y z
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
        (H.up.tail 0))
      (t.form (extend (extend σ)) (resolved r b p rows (.var 0))) := by
  let u : Term (m+2) := .var 0
  have rule : Procedure t [] (.imp (source (full r b) u) (.imp (noSets u)
      (.imp (truthAt u) (resolved r b p rows u)))) :=
    .impIntro (.impIntro (.impElim (removeSites req.book.room.scan.wide paths sc r b rows u)
      (.impElim (fromReply req.book.room.scan.wide r b p rows sub u)
      (.impElim (reduceNumbers req r b nc u)
      (.impElim (.impElim (passSets cap r b u)
        (.impElim (ScanTable.FixedLookup.discharge req r b u) (.logical (.premise (.succ .zero)))))
        (.logical (.premise .zero)))))))
  have law := slot.installScan D room space ok v G B x y z t good (full r b) rule hs ht e
  have old := slot.underLast D ok v G B x y z (slot.setFacts D room gate B x y z)
  let τ := extend (extend σ)
  have eq := (slot.staticForm (Δ := Δ) τ (noSets u) bs).symmEq.eqTrans (t.staticForm τ (noSets u) bt)
  have ready := t.useRow τ (A := noSets u) (B := .imp (truthAt u) (resolved r b p rows u))
    law (old.cast eq)
  have checked := slot.underLast D ok v G B x y z (slot.truthFacts D room.sets.wide tc B x y z)
  have same := (slot.staticForm (Δ := Δ) τ (truthAt u) ts).symmEq.eqTrans (t.staticForm τ (truthAt u) tt)
  exact t.useRow τ (A := truthAt u) (B := resolved r b p rows u) ready (checked.cast same)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
