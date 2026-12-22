import TimeTravelZF.CertificateSessionHistoryStartScope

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
set_option maxHeartbeats 4000000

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

structure VariableRoom (i : Nat) (s : Slot 2) : Prop where
  reader : ReaderFits i s
  lookup : ScanTable.FixedLookup.Room s
  sets : formulaPeak (restoreLaw fixedSites (.var (n := 1) 0)) < s.arity
  numbers : formulaPeak (numbersLaw finalSites (.var (n := 1) 0)) < s.arity
  sites : sitesWidth < s.arity

def variableCapacity (i : Nat) : Capacity (VariableRoom i) := by derive_capacity

def noSucc (q : Program 3) (u : Term m) :=
  (ruleAt (Literal.rule Literal.successorBody) q u).neg

def endCases (r b : Program 3) (p : Program 2) (rows : List Key) (u : Term m) :=
  Formula.imp (off (ScanTable.FixedLookup.NumberGate.menu (full r b) p rows) u)
    (.imp (.imp (off p u) (noSucc (full r b) u))
      (.imp (.imp (off p u) (outerMiss r b u))
        (.imp (.imp (off p u) (remainderHit r u).neg) .falsum)))

def endRule {t : Slot 2} (fit : VariableRoom m t) (r b : Program 3) (p : Program 2)
    (rows : List Key) (sub : keysOf finalSites ⊆ rows) (paths : Handler p) (u : Term (m+2)) :
    Procedure t [] (launchLaw (full r b) u (endCases r b p rows u)) := by
  have gt := fit.lookup.book.room.scan.wide
  let q := full r b
  let scope := Formula.imp (off p u) (remainderHit r u).neg :: Formula.imp (off p u) (outerMiss r b u) ::
    Formula.imp (off p u) (noSucc q u) :: off (ScanTable.FixedLookup.NumberGate.menu q p rows) u ::
    remainingThree q u :: truthAt u :: noSets u :: source q u :: []
  have active : Procedure t scope (source q u) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  have sets := ((passSets fit.sets r b u).impElim
    ((ScanTable.FixedLookup.discharge fit.lookup r b u).impElim active)).impElim
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  have numbers := (reduceNumbers fit.lookup r b fit.numbers u).impElim sets
  have response := (fromReply gt r b p rows sub u).impElim numbers
  have removed := ((removeSites gt paths fit.sites r b rows u).impElim response).impElim
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have old := removed.impElim (.logical (.premise (.succ (.succ (.succ .zero)))))
  have succ : Procedure t scope (noSucc q u) :=
    .impElim (.logical (.premise (.succ (.succ .zero)))) old.conjLeft
  have three : Procedure t scope (remainingThree q u) :=
    .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
  have hit := (old.conjRight.impElim (join gt succ three)).impElim
    (.impElim (.logical (.premise (.succ .zero))) old.conjLeft)
  exact .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro
    (.impElim (.impElim (.logical (.premise .zero)) old.conjLeft) hit))))))))

structure VariableCases (t : Slot 2) (r b : Program 3) (p : Program 2) (rows : List Key)
    (L : HistoryInduction.Language) (Δ : List (Formula 2)) (w g : Term 2)
    (σ : Slots 2 m) (u : Term m) where
  menu : HistoryRow L Δ w g (t.form σ (off (ScanTable.FixedLookup.NumberGate.menu (full r b) p rows) u))
  successor : HistoryRow L Δ w g (t.form σ (.imp (off p u) (noSucc (full r b) u)))
  lookup : HistoryRow L Δ w g (t.form σ (.imp (off p u) (outerMiss r b u)))
  residual : HistoryRow L Δ w g (t.form σ (.imp (off p u) (remainderHit r u).neg))

def startVariable (room : Session.SessionRoom D.k slot) (cap : StallRoom D.k m slot)
    {raw admission : Program 1} (gate : D.site = Mode.Screen.site D.k raw admission)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m) (t : Slot 2) (good : t.Good Δ)
    (fit : VariableRoom m t) (r b : Program 3)
    (e : Proof Δ (.eq (slot.code D.scanner) (t.code (full r b))))
    (p : Program 2) (rows : List Key) (sub : keysOf finalSites ⊆ rows) (paths : Handler p)
    (cases : VariableCases t r b p rows (Inaccessible.Induction.language D.k) Δ
      (.unary .succ (.unary .succ w)) ((slot.stalledScope D ok v G B x y z).tail 0)
      (extend (extend σ)) (.var 0)) :
    let H := slot.trialScope D ok v G B x y z
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
        (H.up.tail 0))
      (slot.form (extend (extend σ))
        (lateIdle D (rise (rise x)) (rise (rise y)) (.var 0)).neg) := by
  have rule := slot.stallRead D room cap gate ok v G B x y z t good fit.reader (full r b) e
    (endRule fit r b p rows sub paths (.var 0))
  exact slot.launchAfterStall D ok v G B x y z
    (HistoryRow.apply (HistoryRow.apply (HistoryRow.apply (HistoryRow.apply rule cases.menu)
      cases.successor) cases.lookup) cases.residual)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
