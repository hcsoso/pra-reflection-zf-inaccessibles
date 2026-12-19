import TimeTravelZF.BoundaryTITowerFresh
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

inductive Later : Term n → Term n → Type where
  | same (g : Term n) : Later g g
  | append {g h : Term n} (x : Term n) : Later g h → Later g (Travel.snoc h x)

def Later.chain {a b c : Term n} (l : Later a b) (r : Later b c) : Later a c :=
  match r with
  | .same _ => l
  | .append x rest => .append x (l.chain rest)

variable {r : Slot n} {v : Term n}
def Slot.later (h : Proof Δ (r.saved G log v w f)) (x : Term n) :
    Proof Δ (r.saved G (Travel.snoc log x) v w f) := by
  have info := Proof.conjRight h
  have valid := Proof.conjRight info
  have le := replaceBound (Travel.Birth.length (Δ := Δ) log x).symmEq (.refl _)
    (withinNext (withinSelf _))
  exact .conjIntro (PhysicalBook.extendTicket x (.conjLeft h)) (.conjIntro (.conjLeft info)
    (.conjIntro (extendBound le (.conjLeft valid)) (.conjRight valid)))

def persist {g : Term n} (l : Later log g) (h : Proof Δ (r.saved G log v w f)) :
    Proof Δ (r.saved G g v w f) := by
  match l with
  | .same _ => exact h
  | .append x rest => exact Slot.later (persist rest h) x

def Slot.useSaved {r : Slot n} (live : Proof Δ (r.saved G log v w (quoted σ A))) :
    Proof Δ (Inputs.row (Nested.test G.level)
      (Nested.config G.budget G.table G.pages G.board (snapshot G.level G.pages G.board)
        log (size log) w (Env.obj w)) (tagTerm 8 (quoted σ A)) r.value r.pointer) := by
  have same := Links.formulaEq (Δ := Δ) (.refl (quoted (n := n) σ A))
  have caller : Proof Δ (ByTable.caller G.budget G.table (snapshot G.level G.pages G.board)
      log (quoted σ A) r.value r.note r.ref v r.images (quoted σ A) w (Env.obj w)) :=
    .conjIntro (.conjLeft live) (.conjIntro same
      (.conjIntro (Cert.Vault.Frozen.codeEq (.conjLeft (.conjRight live)) (.refl _)) (objectFree same)))
  let pkt := Track.Batch.packet r.note r.ref r.images
  have proj : Proof Δ (.eq (fst r.pointer) pkt) := pairFields.left _ _
  have row := ByTable.packetRow caller
  refine Nested.give (.conjIntro ?_ (.impIntro (PRA.under _
    (Nested.encodeData r.images (.conjRight (.conjRight live))))))
  exact (mapTwo ByTable.testAt (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) proj))
    (.refl _)).eqTrans row


end Tower

end TimeTravelZF.Inaccessible.Induction.NumericBridge
