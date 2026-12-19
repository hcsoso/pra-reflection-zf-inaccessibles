import TimeTravelZF.BoundaryTIProvenanceCargoLift
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Travel TreeScan.Travel.Grid TreeScan.Travel.Agreement
open ProofTree ProofTree.Depth Ledger Inputs Inputs.Archive Inputs.Archive.Links
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Travel (snoc)
open TimeTravelZF.Inaccessible.Induction.Transfer
variable {n k : Nat} {Δ : List (Formula n)}
variable {N table p b log labels tape y f x c ctx xs cs z u l a d shelf : Term n}

open TimeTravelZF.Inaccessible.Induction (NumericBridge.Position)
open TimeTravelZF.Inaccessible.Induction.NumericBridge (Tower.price)
open Travel.Funding (required)
open ObjectWalk (DiagonalRead.accepts)
variable {T : Signed.Formula} {ts : List (Term n)}

open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded renaming anchors → seedPair
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming rootFor → rootData, combined → priorGate
open Reindex (emptyFrame compiledTable)

open TimeTravelZF.Inaccessible.Induction.Provenance (intact importRows)
open Arithmetic.Stopping
variable {m : Nat}

open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Journal renaming filed → registered, add → addRecord, nil → noRecords
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming file → fileRecord
variable {scanner : Program 3}

open TimeTravelZF.Inaccessible.Induction.NumericBridge
open Path.Retain
open Outer.Numeric Outer.Numeric.DownLeaf
variable {s w g : Term n}

def protectedTree (k : Nat) (labels tape s w f x c : Term n) :=
  Formula.conj (MobilePair.Tree.ok k labels tape (size tape) s c)
    (.conj (Left.ReserveCheck.tree s w f x c) (Check.tree k s w f x c))

def protectAtom {j : Nat} (lo : 1 < j) (hi : j < 8) :
    Proof Δ (protectedTree k labels tape s w (tagTerm j f) x (Depth.atom w (tagTerm j f) x)) :=
  .conjIntro (mobileAtom lo hi) (.conjIntro
    (ArithmeticLeaf.packet Left.ReserveCheck.packetGuard hi)
    (ArithmeticLeaf.packet (Check.packetGuard k) hi))

def protectPair {v : Term n}
    (L : Proof Δ (protectedTree k labels tape s w f x a))
    (R : Proof Δ (protectedTree k labels tape s w g v b)) :
    let F := joinCode 9 f g
    let X := evidencePair x v
    Proof Δ (protectedTree k labels tape s w F X (TreeScan.node (Cert.header F X w .zero) a b)) :=
  .conjIntro (mobilePair (.conjLeft L) (.conjLeft R))
    (.conjIntro (TagReturn.combine (k := Left.ReserveCheck.packetGuard) .zero
      (.conjLeft (.conjRight L)) (.conjLeft (.conjRight R)))
      (TagReturn.combine (k := Check.packetGuard k) .zero
        (.conjRight (.conjRight L)) (.conjRight (.conjRight R))))

def protectNumber {v : Term n}
    (h : Proof Δ (protectedTree k labels tape s (Env.extended true w v) f x c)) :
    let F := tagTerm 11 f
    let X := tagTerm 4 (Travel.pair v x)
    Proof Δ (protectedTree k labels tape s w F X (TreeScan.node (Cert.header F X w .zero) c .zero)) :=
  .conjIntro (mobileNumber (.conjLeft h))
    (.conjIntro (TagReturn.packNumber (k := Left.ReserveCheck.packetGuard) .zero .zero
      (.conjLeft (.conjRight h)))
      (TagReturn.packNumber (k := Check.packetGuard k) .zero .zero (.conjRight (.conjRight h))))

def protectDenial (G : Tower.Site n) (D : Tower.PairData n) (log w f : Term n) (i : Nat) :
    let r := Tower.fresh G D log w f (i+3)
    Proof Δ (protectedTree G.level labels tape s w (Exit.neg f) r.value
      (denialTree w f r.value r.pointer)) := by
  have ok := protect (Δ := Δ) (k := G.level) (u := D.page) (by omega)
    (modeOf (10+(i+2)) G.level G.budget D.key D.mark D.page D.first D.second w)
  exact .conjIntro (Refill.inert _ _ _ _ _ _ _ _) (Refill.negativeAt _ _ _ _
    (.conjIntro (Left.ReserveCheck.pack _ _ _ _ _ _ _ (.conjLeft ok))
      (Check.pack _ _ _ _ _ _ _ (.conjRight ok))))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
