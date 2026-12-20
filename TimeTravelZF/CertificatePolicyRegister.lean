import TimeTravelZF.CertificatePolicyApps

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

def initialSecure (gt : 3 < slot.arity) (lt : Slot.formulaPeak (startSchema k) < slot.arity)
    (pol : Program 3) (c a : Term n) :
    Procedure slot Δ (secure k (Launch.root k c a) (reg k pol (Launch.root k c a) .zero)) :=
  .impElim (startInstance lt c a _) (.small gt
    ⟨recBase _ (firstRow k) (Batch.Mixed.tick k pol),fun _ _ => trivial⟩)

def instruction (k : Nat) (pol : Program 3) (g i : Term n) :=
  Term.ternary pol i (reg k pol g i) g

def stepRegister (k : Nat) (pol : Program 3) (g i : Term n) :
    ArithmeticRow Δ (.eq (reg k pol g (.unary .succ i))
      (.ternary (Batch.Mixed.machine k) (fst g) (reg k pol g i) (instruction k pol g i))) := by
  let ys := triple i (reg k pol g i) g
  have h : ArithmeticRow Δ (.eq (reg k pol g (.unary .succ i))
      (.app (Batch.Mixed.tick k pol) ys)) :=
    ⟨recStep i g (firstRow k) (Batch.Mixed.tick k pol),fun _ _ => trivial⟩
  exact h.eqTrans (.ternaryApp _ (.unaryApp .leftCode (.project ys 2))
    (.project ys 1) (.refl (.app pol ys)))

def advanceSecure (gt : 3 < slot.arity) (lt : Slot.formulaPeak (advanceSchema k) < slot.arity)
    (ok : Procedure slot Δ (Batch.Mixed.guard k (fst (Launch.root k c a))
      (reg k pol (Launch.root k c a) idx) (instruction k pol (Launch.root k c a) idx)))
    (prev : Procedure slot Δ (secure k (Launch.root k c a) (reg k pol (Launch.root k c a) idx))) :
    Procedure slot Δ (.conj
      (secure k (Launch.root k c a) (reg k pol (Launch.root k c a) (.unary .succ idx)))
      (path k pol (Launch.amount c) (Launch.root k c a) idx)) :=
  .impElim (.impElim (.impElim (advanceInstance lt c a _ _ _)
    (.small gt (stepRegister k pol _ idx))) ok) prev

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
