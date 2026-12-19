import TimeTravelZF.BoundaryTISeedRows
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

def room (M : Funded.Model) (k : Nat) (p : Term n) :
    Proof Δ (Internal.lower (header (M.input k p)).budget (.numeral
      (TimeTravelZF.Inaccessible.Induction.NumericBridge.Tower.grade M.sentence + 2))) := by
  have e := readRoot (Δ := Δ) k (.unary (M.fuel k) p) p
  have h := extendBound (M.room (Δ := Δ) k p)
    (extendBound (fitOfGap (.refl _)) (fitOfGap (addComm _ _)))
  exact replaceBound e.budget.symmEq (.refl _) (withinNext (withinNext (withinNext h)))

def numericalPrice (M : Funded.Model) (k : Nat) (p : Term n) (ts : List (Term n)) :
    Proof Δ (Internal.lower (header (M.input k p)).budget
      (.unary .succ (required (Specialize.actual M.sentence ts)))) := by
  have same := Specialize.staticShape (Δ := Δ) ts 0 (Aux.ArithTransfer.numeric Signed.Term.var M.sentence)
  have cost := TimeTravelZF.Inaccessible.Induction.NumericBridge.Tower.price (TimeTravelZF.Inaccessible.Induction.NumericBridge.Position.root M.sentence) Signed.Term.var (room (Δ := Δ) M k p)
  exact replaceBound (.refl _) (mapOne .succ (mapOne .succ (Proof.conjRight same).symmEq)) cost

def fieldLive (k : Nat) (g : Term n) :
    Proof Δ (Env.live (keyAtRoot k g) (Env.obj (field 11 Reindex.emptyFrame))) := by
  let h := header g
  have succ := Series.next (Δ := Δ) k h.budget h.archive h.base h.height 1
  have pos : Proof Δ (Internal.lower (keyAtRoot k g) .one) :=
    replaceBound succ.symmEq (.refl _) (incBound (fitOfGap (zeroAdd _)))
  have e := (Proof.conjLeft (fieldEq (Δ := Δ) 11 Reindex.emptyFrame)).symmEq.eqTrans Ledger.emptyObjects
  exact Env.liveMap e (Env.emptyLive pos)

def fieldWidth (ok : T.arity ≤ ts.length) :
    Proof Δ (ObjectWalk.DiagonalRead.accepts (size (Env.obj (field 11 Reindex.emptyFrame))) (Specialize.actual T ts)) :=
  Specialize.width ts _ (Matrix.scope (n := 0) T ok).1 (fitOfGap (zeroAdd _))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
