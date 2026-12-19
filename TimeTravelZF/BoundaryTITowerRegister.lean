import TimeTravelZF.BoundaryTITowerPreserve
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

variable {D : PairData n}

def register (G : Site n) (log : Term n) (pos : Position T i A)
    (room : Proof Δ (Internal.lower G.budget (.numeral (grade T + 2))))
    (data : Proof Δ (D.ready G)) (env : Proof Δ (Env.live D.key (Env.obj w)))
    (σ : Nat → Num) (z : Term n) :
    let out := write G D log w σ z i A
    Proof Δ (files G.level G.budget G.table G.pages G.board (snapshot G.level G.pages G.board)
      out.log (size out.log) out.dir w σ z i A) := by
  let out := write G D log w σ z i A
  refine written (log := log) (G := G.update out.log) (D := D) out.dir A pos room data env ?_ ?_
  · rw [writeUpdate]
    exact Later.same _
  · rw [writeUpdate]
    exact fun _ _ _ => rfl

/-- One fresh pair suffices for all deferred numerical obligations.
Every saved reference remains valid in the final journal. -/
def buildArgument (G : Site n) (log labels : Term n) (pos : Position T i A)
    (room : Proof Δ (Internal.lower G.budget (.numeral (grade T + 2))))
    (data : Proof Δ (D.ready G)) (env : Proof Δ (Env.live D.key (Env.obj w)))
    (h : Matches Δ w σ xs A.arity) (ok : Proof Δ (Witness.supports xs z A))
    (call : Proof Δ (target (G.update log) u f x c))
    (same : Proof Δ (compatible (quoted σ A) (tl f)))
    (link : Proof Δ (agreement w u (quoted σ A) (tl f))) :
    let out := write G D log w σ z i A
    Proof Δ (prepared (G.update out.log) labels w (quoted σ A) x c (emit out.dir w σ z i A)) := by
  have rows := register G log pos room data env σ z
  have dest := changeTarget call same link
  exact .conjIntro (preserve (grows G D log w σ z i A) dest)
    (towerProof _ labels h ok rows)

end Tower

end TimeTravelZF.Inaccessible.Induction.NumericBridge
