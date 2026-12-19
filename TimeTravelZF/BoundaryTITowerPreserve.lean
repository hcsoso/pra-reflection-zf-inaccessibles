import TimeTravelZF.BoundaryTITowerWritten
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
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least
open TreeScan.Travel.Grid
open Merge.Reserve.History.Generate.Command

def Site.update (G : Site n) (l : Term n) : Site n := { G with log := l, bound := size l }

theorem writeUpdate (G : Site n) (D : PairData n) (l log w : Term n) (σ : Nat → Num)
    (z : Term n) (i : Nat) (A : Signed.Formula) :
    write (G.update l) D log w σ z i A = write G D log w σ z i A := by
  induction A generalizing log w σ z i with
  | atom _ | neg _ => rfl
  | conj B C ih jh => simp only [write,ih,jh]
  | ex B ih => simp only [write,ih]

def keepDestination (a : Term n) (h : Proof Δ (destination (G.update log) w f x c)) :
    Proof Δ (destination (G.update (Travel.snoc log a)) w f x c) := by
  have r := Proof.conjLeft h
  have call := Proof.conjLeft r
  have guard := Proof.conjRight r
  have page := Proof.conjRight (Proof.conjRight guard)
  have le := replaceBound (Travel.Birth.length (Δ := Δ) log a).symmEq (.refl _)
    (withinNext (withinSelf _))
  exact .conjIntro (.conjIntro
    (.conjIntro (PhysicalBook.extendTicket a (.conjLeft call)) (.conjRight call))
    (.conjIntro (extendBound le (.conjLeft guard)) (.conjIntro (.conjLeft (.conjRight guard))
      (.conjIntro (PhysicalBook.extendTicket a (.conjLeft page)) (.conjRight page))))) (.conjRight h)

def preserve {g : Term n} (l : Later log g) (h : Proof Δ (destination (G.update log) w f x c)) :
    Proof Δ (destination (G.update g) w f x c) := by
  match l with
  | .same _ => exact h
  | .append a rest => exact keepDestination a (preserve rest h)

end Tower

end TimeTravelZF.Inaccessible.Induction.NumericBridge
