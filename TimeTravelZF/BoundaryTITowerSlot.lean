import TimeTravelZF.BoundaryTITowerPrice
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

structure Slot (n : Nat) where
  value : Term n
  note : Term n
  ref : Term n
  images : Term n
  page : Term n
  level : Term n
  first : Term n
  second : Term n
  credit : Term n
  pastA : Term n
  pastB : Term n

def Slot.pointer (r : Slot n) :=
  Loaded.pointer r.note r.ref r.images r.page r.level r.first r.second r.credit r.pastA r.pastB

def directory (rows : Nat → Slot n) : Directory n := fun i => ((rows i).value,(rows i).pointer)

def Slot.live (G : Site n) (r : Slot n) (w f : Term n) :=
  let v := Annotation.frame r.note
  Formula.conj (ByTable.holds G.budget G.table (snapshot G.level G.pages G.board) G.log
    f r.value r.note r.ref v r.images)
    (.conj (.eq (Env.nums v) (Env.nums w))
      (Nested.evidence G.level G.budget G.pages G.board G.bound r.note r.ref r.page r.level
        r.first r.second r.credit r.pastA r.pastB))

def Slot.file {r : Slot n} (live : Proof Δ (r.live G w (quoted σ A))) :
    Proof Δ (Inputs.row (Nested.test G.level)
      (Nested.config G.budget G.table G.pages G.board (snapshot G.level G.pages G.board)
        G.log G.bound w (Env.obj w)) (tagTerm 8 (quoted σ A)) r.value r.pointer) := by
  have same := Links.formulaEq (Δ := Δ) (.refl (quoted (n := n) σ A))
  have caller : Proof Δ (ByTable.caller G.budget G.table (snapshot G.level G.pages G.board)
      G.log (quoted σ A) r.value r.note r.ref (Annotation.frame r.note) r.images (quoted σ A) w (Env.obj w)) :=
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
