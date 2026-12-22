import TimeTravelZF.CertificateScanTableLookupRules

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {i j x y z : Term n}
set_option maxHeartbeats 600000
set_option pp.maxSteps 330

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.UnaryRead (gateResult evaluate live)
open Script.Scan
variable {q : Program 3} {g : Term n}

open Dynamic.Session.Prune (branch negative)
open Inaccessible.Induction.Transfer.Index (legacy)
variable {a b outer : Program 3}

open Inaccessible.Induction.Transfer
open Inaccessible.Induction.Provenance
open Inaccessible.Theory.Compile.TowerReplay (rules)
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer (ControllerSite.At)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection (Replay.headPair Replay.inputs Replay.data)
namespace FixedLookup
variable {u : Term n} {k : Nat}

open FixedBook (full middle)
open Dynamic.Session.Prune (others)

def moveCheck {s t : Program 3} (space : Space slot) (step : Transfers slot s t)
    (h : Procedure slot Δ (TreeScan.provesAt s x g)) :
    Procedure slot Δ (TreeScan.provesAt t x g) := by
  have r := (dataAt (Δ := Δ) space x g (.unary (TreeScan.scan s) x)).conjLeft.impElim
    (.chainEq space.wide (.small space.wide (evaluate s x g).symmEq) h)
  exact enterScan space.wide r.conjLeft ((step x).impElim r.conjRight)

def moveRead {s t : Program 3} (space : Space slot) (step : Transfers slot s t)
    (h : Procedure slot Δ (Read.accepts s u)) : Procedure slot Δ (Read.accepts t u) :=
  join space.wide h.conjLeft (join space.wide h.conjRight.conjLeft
    (moveCheck space step h.conjRight.conjRight))

def pullRead {s t : Program 3} (space : Space slot) (step : Transfers slot s t)
    (off : Procedure slot Δ (Read.accepts t u).neg) : Procedure slot Δ (Read.accepts s u).neg :=
  .impElim (.impIntro (.impIntro (.impElim (.logical (.premise (.succ .zero)))
    (moveRead space step (.logical (.premise .zero)))))) off

structure Room (s : Slot 2) : Prop where
  book : FixedBook.Requirements s
  clash : Slot.formulaPeak (stable clashRule) < s.arity
  index : Slot.formulaPeak (stable FixedBook.listRule) < s.arity
  clashRuleOk : Slot.formulaPeak (Lift.schema clashRule) < s.arity
  splitRuleOk : Slot.formulaPeak (Lift.schema splitRule) < s.arity
  instRuleOk : Slot.formulaPeak (Lift.schema TreeScan.Inst.rule) < s.arity
  successorOk : Slot.formulaPeak (Lift.schema (Literal.rule Literal.successorBody)) < s.arity
  casesOk : Slot.formulaPeak (schema Index.entries) < s.arity

def toFull (room : Room slot) (r b : Program 3) : Transfers slot base (full r b) := by
  intro m Γ x
  have space := room.book.room.scan
  have h : Procedure slot (TreeScan.accepted base x :: Γ) (TreeScan.accepted base x) :=
    .logical (.premise .zero)
  exact .impIntro (Lift.accepts space b ((toMiddle space room.clash room.index r x).impElim h))

def down (room : Room slot) (r b : Program 3)
    (off : Procedure slot Δ (Frozen.Registers.disabled (full r b) u))
    (more : Procedure slot Δ (others (full r b) u)) :
    Procedure slot Δ (excluded base u) := by
  have space := room.book.room.scan
  have gt := space.wide
  have step : Transfers slot base (full r b) := toFull room r b
  have nr := pullRead space step (u := u) off.conjLeft
  have nc := pull gt step (Lift.cut _ _ _ _ _) room.book.lift.cutOk off.conjRight.conjLeft
  have na := pull gt step (ignore (clash _ _ _ _ _)) room.clashRuleOk more.conjRight.conjRight.conjRight
  have np := pull gt step (Lift.unary 3 _ _ _ _ _ _ _) room.book.lift.unpackOk off.conjRight.conjRight.conjLeft
  have nw := pull gt step (Lift.unary 6 _ _ _ _ _ _ _) room.book.lift.witnessOk off.conjRight.conjRight.conjRight
  have ns := pull gt step (ignore (split _ _ _ _ _)) room.splitRuleOk more.conjRight.conjRight.conjLeft
  have ni := pull gt step (inst _ _ _ _ _) room.instRuleOk more.conjRight.conjLeft
  exact join gt nr (join gt nc (join gt na (join gt np (join gt nw (join gt ns ni)))))

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
