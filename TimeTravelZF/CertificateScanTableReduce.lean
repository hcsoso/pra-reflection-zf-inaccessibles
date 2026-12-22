import TimeTravelZF.CertificateScanTableMove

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
open Lowering TreeScan.Travel.Inputs.Archive
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer renaming restriction → restrictionOf
namespace FixedBook
open Inaccessible.Induction.Provenance
open Dynamic.Session.Prune (peel others)

structure Requirements (s : Slot 2) : Prop where
  room : Slot.ScanRoom s
  books : bound < s.arity
  lift : Lift.Width s

def reduce (req : Requirements slot) (r b : Program 3) (u : Term n)
    (off : Procedure slot Δ (Frozen.Registers.disabled (full r b) u))
    (miss : Procedure slot Δ (outside r b (Slot.registerNode u) (Slot.registerContext u)))
    (neg : Procedure slot Δ (others (Reader.scanner r) u))
    (hit : Procedure slot Δ (TreeScan.enabled (full r b) (full r b)
      (Slot.registerNode u) (Slot.registerContext u))) :
    Procedure slot Δ (TreeScan.enabled r (Reader.scanner r) (Slot.registerNode u) (Slot.registerContext u)) := by
  have space := req.room.scan
  have gt := space.wide
  have noKeep := (Dynamic.Session.BookRead.exclude req.room.books .zero .zero off.conjLeft).conjLeft
  have c := Lift.pull space (Lift.cut _ _ _ _ _) req.lift.cutOk listRule b off.conjRight.conjLeft
  have k := Lift.pull space (Lift.keep 2 _ _ _ _ _) req.lift.keepOk listRule b noKeep
  have w := Lift.pull space (Lift.unary 6 _ _ _ _ _ _ _) req.lift.witnessOk listRule b off.conjRight.conjRight.conjRight
  have p := Lift.pull space (Lift.unary 3 _ _ _ _ _ _ _) req.lift.unpackOk listRule b off.conjRight.conjRight.conjLeft
  have first := classify req.room req.books r b off.conjLeft miss hit
  have inst := peel gt neg.conjLeft first
  have split := peel gt neg.conjRight.conjLeft inst
  have cut := peel gt neg.conjRight.conjRight.conjLeft split
  have basic := peel gt neg.conjRight.conjRight.conjRight (peel gt c cut)
  exact peel gt k (peel gt p (peel gt w basic))

def reduction (r b : Program 3) (u : Term n) :=
  let x := Slot.registerNode u
  let g := Slot.registerContext u
  Formula.imp (Frozen.Registers.disabled (full r b) u)
    (.imp (outside r b x g) (.imp (others (Reader.scanner r) u)
      (.imp (TreeScan.enabled (full r b) (full r b) x g) (TreeScan.enabled r (Reader.scanner r) x g))))

def reductionProof (req : Requirements slot) (r b : Program 3) (u : Term n) :
    Procedure slot Δ (reduction r b u) :=
  .impIntro (.impIntro (.impIntro (.impIntro (reduce req r b u
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))))))

end FixedBook

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
