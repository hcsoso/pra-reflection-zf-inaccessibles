import TimeTravelZF.CertificateReplyAllocate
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

namespace Runtime
variable {r : Slot n} {v j : Term n}

def clean (G : Site n) (f v w : Term n) :=
  ObjectWalk.Joint.valid f f (snapshot G.level G.pages G.board) v (Env.obj w)

def useSaved (free : Proof Δ (clean G f r.images w)) (live : Proof Δ (r.saved G log v w f)) :
    Proof Δ (Inputs.row (Nested.test G.level)
      (Nested.config G.budget G.table G.pages G.board (snapshot G.level G.pages G.board)
        log (size log) w (Env.obj w)) (tagTerm 8 f) r.value r.pointer) := by
  have same := Links.formulaEq (Δ := Δ) (.refl f)
  have caller : Proof Δ (ByTable.caller G.budget G.table (snapshot G.level G.pages G.board)
      log f r.value r.note r.ref v r.images f w (Env.obj w)) :=
    .conjIntro (.conjLeft live) (.conjIntro same
      (.conjIntro (Cert.Vault.Frozen.codeEq (.conjLeft (.conjRight live)) (.refl _)) free))
  let pkt := Track.Batch.packet r.note r.ref r.images
  have proj : Proof Δ (.eq (fst r.pointer) pkt) := pairFields.left _ _
  have row := ByTable.packetRow caller
  refine Nested.give (.conjIntro ?_ (.impIntro (PRA.under _
    (Nested.encodeData r.images (.conjRight (.conjRight live))))))
  exact (mapTwo ByTable.testAt (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) proj))
    (.refl _)).eqTrans row


end Runtime
end Tower
end TimeTravelZF.Inaccessible.Induction.NumericBridge