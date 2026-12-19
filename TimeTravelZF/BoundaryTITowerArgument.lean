import TimeTravelZF.BoundaryTITowerAllocate
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.NumericBridge
open Arithmetic Arithmetic.Program PRLogic PRA Aux
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library Library.Encode Source.Quote
open TreeScan.Travel.Agreement.ProofTree.Depth
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}
  {xs : List (Term n)} {σ : Nat → Num} {d : Nat} {D : Signed.Atom}
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan Lowering
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
variable {N p s log f g c u a b : Term n} {A B : Signed.Formula}
open Inputs.Archive Inputs.Archive.Links
open Inputs ProofTree
open Cert (header)
open Track.Batch (baseAt testAt)
variable {z : Term n} {i : Nat}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Ledger
variable {k : Nat} {tab board bound labels : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot)
namespace Tower
variable {G : Site n} {T : Signed.Formula}
open Deduction.Permanent
open Track.Batch (noteAt refAt images)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth
open Aux.Replay (sourceGrade)

def argument (rows : Nat → Slot n) (labels : Term n) (pos : Position T i A)
    (room : Proof Δ (Internal.lower G.budget (.numeral (grade T + 2))))
    (data : Proof Δ (allocation G rows w σ z i A))
    (h : Matches Δ w σ xs A.arity) (ok : Proof Δ (Witness.supports xs z A))
    (t : Checked Δ G u f x c w σ (.neg A)) :
    Proof Δ (prepared G labels w (quoted σ A) x c (emit (directory rows) w σ z i A)) := by
  have r := t.callback
  exact send _ labels h ok (install rows A pos room data) (.conjLeft r)
    (.conjLeft (.conjRight r)) (.conjRight (.conjRight r))

def start (scope : A.arity ≤ xs.length)
    (no : Proof Δ (Answers.oracle A .one (Answers.pack xs)))
    (t : Checked Δ G u f x c (NumericBridge.frameOf w xs) Signed.Term.var A) :
    Proof Δ (offer A G (seed xs) u f x c (NumericBridge.frameOf w xs) Signed.Term.var
      (Answers.vector (Answers.width A) (Answers.pack xs)) 0 A) :=
  dispatch (Position.root A) t (atTuple w xs scope (Answers.enough (Answers.root A false)))
    (Stored.add no (Stored.empty _)) (memHead _ _)

end Tower

end TimeTravelZF.Inaccessible.Induction.NumericBridge
