import TimeTravelZF.CertificateSessionFinalRegister

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly Walk
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template
open Template.Standard (Stable Admissible Populated)
open HistoryInduction (Language Family member more instanceFor)
variable {m : Nat} {Δ : List (Formula 2)} {w g a : Term 2} {σ : Slots 2 m}
variable {L : Language}
variable (slot : Slot 2)

open Inaccessible.Induction.Provenance
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
variable {G : Ambient Δ w}


open Restart.Cutoff.Guarded


open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → prefixTest
open Inaccessible.Induction.Transfer.Funded (Model Packed.input Packed.fuel)
open Inaccessible.Induction.Countdown renaming lifted → upR
open TreeScan.Travel
set_option maxHeartbeats 4000000

open Dynamic
variable (D : Session)

open TreeScan Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay (headPair books inputs)
variable {n : Nat} {Γ : List (Formula n)}

def registerNode (u : Term n) := Travel.snd (headPair (Travel.snd (Travel.snd u)))
def registerContext (u : Term n) := Travel.fst (inputs (Travel.snd (Travel.snd u)))
def registerLog (u : Term n) := Travel.fst (books (Travel.snd (Travel.snd u)))

def currentFacts (x u : Term n) :=
  let g := Dynamic.packed D.fuel D.k x
  let i := Travel.fst u
  Formula.conj (secure D.k g (Restart.reg D.k D.policy g i))
    (.conj (Dynamic.runningAt D.fuel D.site D.scanner x (registerLog u))
      (TreeScan.provesAt D.scanner (registerNode u) (registerContext u)))

def examineRegister (room : SeedRoom D.k slot) (x y u : Term n)
    (h : Procedure slot Γ (D.registeredAt x y u)) :
    Procedure slot Γ (currentFacts D x u) := by
  have safe := inductionSafe (Δ := Γ) room.toRoom D.policy (.unary (packedCost D.fuel) x) x
    (Travel.fst u)
  have data := h.conjLeft.conjLeft.conjLeft.conjLeft
  have both := Entries.Variable.separate room data.conjRight.conjLeft
  have sites := data.conjLeft.conjRight.conjRight.conjRight.conjLeft
  have site := h.conjRight.conjRight.conjLeft
  have scan := site.conjRight.conjRight.conjRight.conjRight.conjRight.conjRight
  exact join room.wide (safe.impElim (slot.passedRegister D x y u h))
    (join room.wide (join room.wide both sites) scan)

def terminal (x y u : Term n) :=
  Formula.conj (finalRegister D x y u) (currentFacts D x u)

def inspectFinal (room : SeedRoom D.k slot) (x y : Term n) {Ξ : List (Formula (n+1))}
    (h : Procedure slot Ξ (Register.last (occurrences D x y))) :
    Procedure slot Ξ (terminal D (rise x) (rise y) (.var 0)) := by
  have final := slot.readFinal D room.wide x y h
  exact join room.wide final (slot.examineRegister D room (rise x) (rise y) (.var 0) final.conjLeft)

def atMaximum (room : SeedRoom D.k slot)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m) :
    let H := slot.trialScope D ok v G B x y z
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
        (H.up.tail 0))
      (slot.form (extend (extend σ)) (terminal D (rise (rise x)) (rise (rise y)) (.var 0))) := by
  let H := slot.trialScope D ok v G B x y z
  have law : Procedure slot [Register.last (occurrences D (rise x) (rise y))]
      (terminal D (rise (rise x)) (rise (rise y)) (.var 0)) :=
    slot.inspectFinal D room (rise x) (rise y) (.logical (.premise .zero))
  exact Row.history (law.run ok v.up.up H.up) _

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
