import TimeTravelZF.CertificateSessionGraphFileFacts
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.GraphFile
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
open Arithmetic.Certificate.Parameter
variable {n k : Nat} {Δ : List (Formula n)}
variable {N table p labels tape log shelf x u a d y : Term n}
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
open TreeScan.ClosedUse (form)

def law (k : Nat) (σ : Fin 13 → Term n) :=
  let N := σ 0
  let table := σ 1
  let p := σ 2
  let labels := σ 3
  let tape := σ 4
  let log := σ 5
  let shelf := σ 6
  let x := σ 7
  let z := σ 8
  let u := σ 9
  let a := σ 10
  let d := σ 11
  let y := σ 12
  let after := Collect.Callback.counter.logAt k N x z u a d log y
  Formula.imp (CollectionFile.record k N table p labels tape log shelf)
    (.imp (Travel.slot p d u) (.imp (.eq d (.unary .succ a))
    (.imp (.eq (width k u) (.unary .succ x))
    (.imp (Env.live x (Env.obj y)) (.imp (Collect.reserve k N u y)
      (CollectionFile.record k N table p labels tape after (snoc shelf .zero)))))))

def write (old : Proof Δ (CollectionFile.record k N table p labels tape log shelf))
    (slot : Proof Δ (Travel.slot p d u))
    (time : Proof Δ (.eq d (.unary .succ a)))
    (widthEq : Proof Δ (.eq (width k u) (.unary .succ x)))
    (live : Proof Δ (Env.live x (Env.obj y)))
    (guard : Proof Δ (Collect.reserve k N u y)) (z : Term n) :
    Proof Δ (CollectionFile.record k N table p labels tape
      (Collect.Callback.counter.logAt k N x z u a d log y) (snoc shelf .zero)) :=
  .conjIntro (CollectionFile.add Collect.Callback.counter.large x z y (form Collect.Callback.counter.source)
    slot time (.conjLeft old))
    (Collect.Callback.counter.register (replaceBound widthEq.symmEq (.refl _) (withinNext live))
      slot time guard (.conjRight old) x z)

def proof (k : Nat) (σ : Fin 13 → Term n) : Proof [] (law k σ) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_)))))
  exact write (k := k) (N := σ 0) (table := σ 1) (p := σ 2) (labels := σ 3)
    (tape := σ 4) (log := σ 5) (shelf := σ 6) (x := σ 7) (u := σ 9) (a := σ 10)
    (d := σ 11) (y := σ 12)
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero)) (σ 8)

theorem lawSub (k : Nat) (σ : Fin 13 → Term n) : (law k Term.var).subst σ = law k σ := by
  (subst_formulas law)
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law k Term.var) < S.arity)
    (σ : Fin 13 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof _ _) bound

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.GraphFile
