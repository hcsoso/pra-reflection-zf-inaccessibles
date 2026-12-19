import TimeTravelZF.BoundaryTISeedProtection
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

open TimeTravelZF.Inaccessible.Induction
open TreeScan.Library Library.Encode Source.Quote
open Tower (agreesOn lengthAtLeast)
open Aux (Num subTerm)

def retag (e : Proof Δ (.eq f g)) (h : Proof Δ (protectedTree k labels tape s w g x c)) :
    Proof Δ (protectedTree k labels tape s w f x c) :=
  .conjIntro (.conjLeft h) (.conjIntro
    (Parametric.relabel (.refl _) e.symmEq (.refl _) (.conjLeft (.conjRight h)))
    (Parametric.relabel (.refl _) e.symmEq (.refl _) (.conjRight (.conjRight h))))

def protectWritten {log w z : Term n} {σ : Nat → Num} {i : Nat}
    (G : Tower.Site n) (D : Tower.PairData n) (dir : Directory n) (A : Signed.Formula)
    (slice : agreesOn dir (Tower.write G D log w σ z i A).dir i A) :
    let r := TimeTravelZF.Inaccessible.Induction.NumericBridge.emit dir w σ z i A
    Proof Δ (protectedTree G.level labels tape s w (quoted σ A) r.value r.tree) := by
  match A with
  | .atom (.eq a b) =>
    have e : Proof Δ (.eq (quoted σ (.atom (.eq a b)))
        (joinCode 6 (val (num (subTerm σ a))) (val (num (subTerm σ b))))) :=
      Encode.tag 6 (Encode.join (ident _) (ident _))
    exact retag e (protectAtom (j := 6) (by decide) (by decide))
  | .atom (.lt a b) =>
    have e : Proof Δ (.eq (quoted σ (.atom (.lt a b)))
        (joinCode 7 (val (num (subTerm σ a))) (val (num (subTerm σ b))))) :=
      Encode.tag 7 (Encode.join (ident _) (ident _))
    exact retag e (protectAtom (j := 7) (by decide) (by decide))
  | .neg B =>
    have len := lengthAtLeast B
    have atSlot := slice (i+3) (by omega) (by
      rw [Answers.table.eq_def,List.length_cons,List.length_cons]
      change i+3 < i + ((Answers.table B).length+1+1)
      omega)
    simp only [TimeTravelZF.Inaccessible.Induction.NumericBridge.emit,atSlot]
    have e : Proof Δ (.eq (quoted σ (.neg B)) (tagTerm 8 (quoted σ B))) := Encode.tag 8 (ident _)
    exact retag e (protectDenial G D log w (quoted σ B) i)
  | .conj B C =>
    let L := Tower.write G D log w σ (fst z) (i+2) B
    let cut := i+2+(Answers.table B).length
    let R := Tower.write G D L.log w σ (snd z) cut C
    have parts := Tower.agreesOn.split (l := L) (r := R) slice
    have e : Proof Δ (.eq (quoted σ (.conj B C)) (joinCode 9 (quoted σ B) (quoted σ C))) :=
      Encode.tag 9 (Encode.join (ident _) (ident _))
    exact retag e (protectPair
      (protectWritten (log := log) (w := w) (z := fst z) (σ := σ) G D dir B parts.1)
      (protectWritten (log := L.log) (w := w) (z := snd z) (σ := σ) G D dir C parts.2))
  | .ex B =>
    have e : Proof Δ (.eq (quoted σ (.ex B)) (tagTerm 11 (quoted (Aux.under σ) B))) :=
      Encode.tag 11 (ident _)
    refine retag e (protectNumber (v := fst z) (protectWritten (log := log)
      (w := Env.extended true w (fst z)) (z := snd z) (σ := Aux.under σ)
      (i := i+2) G D dir B ?_))
    intro j lo hi
    exact slice j (by omega) (by
      rw [Answers.table.eq_def,List.length_cons,List.length_cons]
      change j < i + ((Answers.table B).length+1+1)
      omega)
termination_by structural A

def protectReply (G : Tower.Site n) (D : Tower.PairData n) (log w z : Term n)
    (i : Nat) (A : Signed.Formula) :
    let out := Tower.write G D log w Signed.Term.var z i A
    let r := TimeTravelZF.Inaccessible.Induction.NumericBridge.emit out.dir w Signed.Term.var z i A
    Proof Δ (protectedTree G.level labels tape s w (quoted Signed.Term.var A) r.value r.tree) :=
  protectWritten (log := log) (w := w) (z := z) (σ := Signed.Term.var) (i := i)
    G D _ A (fun _ _ _ => rfl)

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
