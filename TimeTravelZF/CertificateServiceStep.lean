import TimeTravelZF.CertificateServiceMove

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Service
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Transfer.Funded (Model)
open Frozen Frozen.Services
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open TimeTravelZF.JournalEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming state → sharedState, advanced → sharedAdvance, stateSubst → serviceSubst
variable {n k : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {M : Model} {init : Program 1} {rest fallback scanner : Program 3}
variable {a t u v j table : Term n} {cmd : Program 2}
set_option maxHeartbeats 4000000

structure Space (M : Model) (k : Nat) (slot : Slot 2) : Prop where
  wide : 3 < slot.arity
  fields : Slot.formulaPeak Procedure.fieldSchema < slot.arity
  gate : Slot.formulaPeak (gateLaw M k) < slot.arity

def Step (slot : Slot 2) (M : Model) (k : Nat) (init : Program 1)
    (rest fallback scanner : Program 3) (cmd : Program 2) :=
  ∀ {m : Nat} {Γ : List (Formula m)} {x y z : Term m},
    Procedure slot Γ (sharedState M k init rest fallback scanner x y z) →
    Procedure slot Γ (Frozen.serve M k z) →
    Procedure slot Γ (sharedAdvance M k init rest fallback scanner x y z (.binary cmd x z))

def advance (room : Space M k slot) (step : Step slot M k init rest fallback scanner cmd)
    (ih : Procedure slot Δ (Services.invariant M k init rest fallback scanner a table
      (loop M k cmd a t j) j))
    (yes : Procedure slot Δ (Frozen.serve M k (loop M k cmd a t j))) :
    Procedure slot Δ (Services.invariant M k init rest fallback scanner a table
      (loop M k cmd a t (.unary .succ j)) (.unary .succ j)) := by
  let x := loop M k cmd a t j
  let y := loop M k cmd a t (.unary .succ j)
  let gt := room.wide
  have h := (guardAt room.gate j x (Travel.pair a t)).conjLeft.impElim yes
  have eq := (casesAt gt room.fields M k cmd a t j).conjLeft.impElim h
  have done := step ih.conjLeft yes
  have time := ih.conjRight.impElim yes
  have le := ((Procedure.shiftBound (Γ := Δ) gt (clock (.binary cmd a x)) (clock x) j).impElim
    done.conjLeft).impElim time
  have e : Procedure slot Δ (.eq (clock (.binary cmd a x)) (clock y)) :=
    .unary gt .leftCode (.unary gt .leftCode (.symm gt eq))
  exact join gt (move gt (.symm gt eq) done.conjRight)
    (constant gt (.bound gt e (.small gt (.refl _)) le))

def hold (room : Space M k slot)
    (ih : Procedure slot Δ (Services.invariant M k init rest fallback scanner a table
      (loop M k cmd a t j) j))
    (no : Procedure slot Δ (Frozen.serve M k (loop M k cmd a t j)).neg) :
    Procedure slot Δ (Services.invariant M k init rest fallback scanner a table
      (loop M k cmd a t (.unary .succ j)) (.unary .succ j)) := by
  let x := loop M k cmd a t j
  let gt := room.wide
  have h := deny gt (guardAt room.gate j x (Travel.pair a t)).conjRight no
  have eq := (casesAt gt room.fields M k cmd a t j).conjRight.impElim h
  have e := Procedure.symm gt eq
  have r := noService gt e no
  refine join gt (move gt e ih.conjLeft) ?_
  exact .impElim (.small gt (.impIntro (.impIntro (.absurd
    (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))) r

def progress (room : Space M k slot) (step : Step slot M k init rest fallback scanner cmd)
    (ih : Procedure slot Δ (Services.invariant M k init rest fallback scanner a table
      (loop M k cmd a t j) j)) :
    Procedure slot Δ (Services.invariant M k init rest fallback scanner a table
      (loop M k cmd a t (.unary .succ j)) (.unary .succ j)) := by
  refine .impElim (.impIntro (byCases (A := Frozen.serve M k (loop M k cmd a t j)) room.wide
    (.impIntro ?_) (.impIntro ?_))) ih
  · exact advance room step (.logical (.premise (.succ .zero))) (.logical (.premise .zero))
  · exact hold room (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Service
