import TimeTravelZF.CertificateSessionHistoryStartRouted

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

def noGate (f : Program 1) (u : Term m) := (Formula.eq (.unary f u) .one).neg

def sameGate (t : Slot 2) (gt : 3 < slot.arity) (ht : 3 < t.arity)
    (τ : Slots 2 (m+2)) {f g : Program 1} (e : Proof Δ (.eq (slot.code f) (t.code g))) :
    Proof Δ (.eq (slot.form τ (noGate f (.var 0))) (t.form τ (noGate g (.var 0)))) := by
  have arg : Proof Δ (.eq (slot.expr (τ 0) (.var 0)) (t.expr (τ 0) (.var 0))) := .refl _
  have one : termPeak (.one (n := m+2)) < 4 := by change 0 < 4; decide
  exact sameNot τ (Template.pairMove 1 (ScanTable.Bridge.unary (τ 0) e arg)
    (ScanTable.Bridge.unchanged (τ 0) .one (Nat.lt_of_lt_of_le one gt) (Nat.lt_of_lt_of_le one ht)))

/-- A unary marker carries the guarded code. Its transfer can use symbol
    validity but cannot unfold either of the defining recursion equations. -/
def sameGateChannel (t : Slot 2) (good : t.Good Δ) (i : Program slot.arity) (g : Program 1)
    (label : slot.unarySymbols (channel i) = t.code g) :
    Proof Δ (.eq (slot.code (unaryMark i)) (t.code g)) := by
  rw [markCode,label]
  exact RootCode.yes _ _ (Slot.valid good g)

def readMenu (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m) (t : Slot 2) (gt : 3 < slot.arity) (ht : 3 < t.arity)
    (p : Program 2) (f : Program 1)
    (e : Proof Δ (.eq (slot.code f) (t.code (menuUnary p))))
    (denied : Procedure slot (stalled D B x y z) (noGate f (.var 0))) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      ((slot.stalledScope D ok v G B x y z).tail 0) (t.form (extend (extend σ)) (off p (.var 0))) :=
  (slot.stallRow D ok v G B x y z denied).cast
    (slot.sameGate t gt ht (extend (extend σ)) e)

def successorGate {L : HistoryInduction.Language} (gt : 3 < slot.arity)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (q : Program 3) (p : Program 2) (u : Term m)
    (path : Part (Literal.gateCode Literal.successorBody) p) :
    HistoryRow L Δ w (G.tail 0) (slot.form σ (.imp (off p u) (noSucc q u))) := by
  have law : Procedure slot [] (.imp (off p u) (noSucc q u)) :=
    .impIntro (exclude gt path q (.logical (.premise .zero)))
  exact Row.history (law.run ok v G) L

def launchCases (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m) (t : Slot 2) (good : t.Good Δ)
    (gt : 3 < slot.arity) (ht : 3 < t.arity)
    (r b : Program 3) (p : Program 2) (rows : List Key) (f : Program 1)
    (path : Part (Literal.gateCode Literal.successorBody) p)
    (e : Proof Δ (.eq (slot.code f) (t.code (menuUnary (menu (full r b) p rows)))))
    (denied : Procedure slot (stalled D B x y z) (noGate f (.var 0)))
    (noLookup : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      ((slot.stalledScope D ok v G B x y z).tail 0)
      (t.form (extend (extend σ)) (.imp (off p (.var 0)) (outerMiss r b (.var 0)))))
    (noResidual : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      ((slot.stalledScope D ok v G B x y z).tail 0)
      (t.form (extend (extend σ)) (.imp (off p (.var 0)) (remainderHit r (.var 0)).neg))) :
    VariableCases t r b p rows (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      ((slot.stalledScope D ok v G B x y z).tail 0) (extend (extend σ)) (.var 0) where
  menu := slot.readMenu D ok v G B x y z t gt ht _ f e denied
  successor := t.successorGate ht good v.up.up (slot.stalledScope D ok v G B x y z) _ _ (.var 0) path
  lookup := noLookup
  residual := noResidual

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
