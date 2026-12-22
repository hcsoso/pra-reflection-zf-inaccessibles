import TimeTravelZF.CertificateScanTableStrip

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
def body (r : Program 3) := Literal.steps (Reader.basic r)
def middle (r : Program 3) := overlay (Reader.scanner r) listRule
def full (r b : Program 3) := overlay (middle r) b

def outside (r b : Program 3) (x g : Term n) :=
  Formula.conj (TreeScan.enabled b (full r b) x g).neg
    (TreeScan.enabled listRule (middle r) x g).neg

/-- After excluding the two lookup tests and restriction, the scanner must
have passed the literal layer. Child results still belong to Reader.scanner. -/
def classify (room : Slot.ScanRoom slot) (wide : bound < slot.arity)
    (r b : Program 3)
    (off : Procedure slot Δ (restrictionOf (full r b) x g).neg)
    (miss : Procedure slot Δ (outside r b x g))
    (hit : Procedure slot Δ (TreeScan.enabled (full r b) (full r b) x g)) :
    Procedure slot Δ (TreeScan.enabled (body r) (Reader.scanner r) x g) :=
  removeBooks room wide (Reader.scanner r) b (Reader.scanner r) (body r) off
    (unroll room.scan miss.conjLeft miss.conjRight hit)

def classification (r b : Program 3) (x g : Term n) :=
  Formula.imp (restrictionOf (full r b) x g).neg (.imp (outside r b x g)
    (.imp (TreeScan.enabled (full r b) (full r b) x g)
      (TreeScan.enabled (body r) (Reader.scanner r) x g)))

def classificationProof (room : Slot.ScanRoom slot) (wide : bound < slot.arity)
    (r b : Program 3) (x g : Term n) : Procedure slot Δ (classification r b x g) :=
  .impIntro (.impIntro (.impIntro (classify room wide r b
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero)))))

end FixedBook

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
