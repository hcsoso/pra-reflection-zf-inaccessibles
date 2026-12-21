import TimeTravelZF.CertificateSessionLinkSwitch

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate Launch.BankSeed.Numerals
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000

namespace TagChoice

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming switchAt → chooseCommand, tagged → taggedWord, testTag → compareTag
open TreeScan.Travel.Agreement ProofTree
variable {i v x y : Term n}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller (liftCommand liftEq)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt roofTicket roofEq firstTicket firstEq target targetEq finish)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Prepare (router untouched)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule (selectCode)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch (nextTag nextEq)

def callOrder (k : Nat) (v t : Term n) :=
  Batch.Mixed.original (.binary (Command.expandCode k) v t)

def linkLaw (k : Nat) (i v g a b c x t y : Term n) :=
  let p := Travel.pair x (Travel.pair t y)
  let q := Travel.pair c p
  let r := Travel.pair b q
  let s := Travel.pair a r
  let w := fun j z => Travel.pair v (taggedWord j z)
  Formula.conj (.eq (.ternary firstTicket i (w 10 p) g) (Batch.Mixed.requestInsert x))
    (.conj (.eq (.ternary (nextTag 10) i (w 10 p) g) (taggedWord 11 (Travel.pair v p)))
    (.conj (.eq (.ternary roofTicket i (w 11 q) g) (pairOrder v))
    (.conj (.eq (.ternary (nextTag 11) i (w 11 q) g) (taggedWord 12 (Travel.pair v q)))
    (.conj (.eq (.ternary roofTicket i (w 12 r) g) (pairOrder v))
    (.conj (.eq (.ternary (nextTag 12) i (w 12 r) g) (taggedWord 13 (Travel.pair v r)))
      (.eq (.ternary (liftCommand k target) i (w 13 s) g) (callOrder k v t)))))))

def linkSchema (k : Nat) : Formula 9 :=
  linkLaw k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8)

def linkProof (k : Nat) : Proof [] (linkSchema k) :=
  .conjIntro (firstEq _ _ _ _ _) (.conjIntro (nextEq 10 _ _ _ _)
    (.conjIntro (roofEq _ _ _ _) (.conjIntro (nextEq 11 _ _ _ _)
    (.conjIntro (roofEq _ _ _ _) (.conjIntro (nextEq 12 _ _ _ _)
      ((liftEq k target _ _ _ _).eqTrans
        (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
          (mapTwo (Command.expandCode k) (.refl _) (targetEq _ _ _ _ _ _ _ _ _))))))))))

def linkAt (lt : Slot.formulaPeak (linkSchema k) < slot.arity) (i v g a b c x t y : Term n) :
    Procedure slot Δ (linkLaw k i v g a b c x t y) := by
  let σ : Fin 9 → Term n :=
    Fin.cases i (Fin.cases v (Fin.cases g (
      Fin.cases a (Fin.cases b (Fin.cases c (
      Fin.cases x (Fin.cases t (Fin.cases y Fin.elim0))))))))
  have r : Procedure slot Δ ((linkSchema k).subst σ) := .fixed σ (linkProof k) lt
  have e : (linkSchema k).subst σ = linkLaw k i v g a b c x t y := by
    simp only [linkSchema,linkLaw,Formula.subst,Term.subst_ternary,Term.subst]
    (subst_formulas Batch.Mixed.requestInsert callOrder pairOrder taggedWord Travel.pair)
    all_goals simp only [Generate.decode,fst,snd,Term.subst_unary,Term.subst]
    all_goals rfl
  rw [e] at r
  exact r

end TagChoice
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded