import TimeTravelZF.CertificatePolicyRestore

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

open Inaccessible.Induction.Transfer.Funded
open Travel.Funding (depth demand required)
open Theory.Compile (asserted)
open Script.Scan
variable {M : Model} {p data : Term n}

variable {src : Row n} {labels extra u : Term n}

def restoreSchema (k : Nat) : Formula 17 :=
  restore k (.var 0) (.var 1) (.var 2) ⟨.var 6,.var 7,.var 8,.var 9,.var 10,.var 11,.var 12,.var 13,.var 14,.var 15,.var 16⟩
    (.var 3) (.var 4) (.var 5)

def restoreAt (lt : Slot.formulaPeak (restoreSchema k) < slot.arity)
    (c b p : Term n) (src : Row n) (labels extra u : Term n) :
    Procedure slot Δ (restore k c b p src labels extra u) := by
  let f : Fin 17 → Term n :=
    Fin.cases c (Fin.cases b (Fin.cases p (
      Fin.cases labels (Fin.cases extra (Fin.cases u (
      Fin.cases src.log (Fin.cases src.board (Fin.cases src.key (
      Fin.cases src.marker (Fin.cases src.amount (Fin.cases src.first (
      Fin.cases src.second (Fin.cases src.domain (triple src.graph src.grade src.tape))))))))))))))
  have h : Procedure slot Δ ((restoreSchema k).subst f) :=
    .fixed f (restoreProof k _ _ _ _ _ _ _) lt
  rw [restoreSchema,restoreSub] at h
  exact h

structure LoadRoom (k : Nat) (slot : Slot 2) : Prop extends SeedRoom k slot where
  restoreBound : Slot.formulaPeak (restoreSchema k) < slot.arity

def bootRows (room : LoadRoom k slot) (M : Model) (pol : Program 3) (extra : Term n)
    (h : Procedure slot Δ (available k (History.header (M.input k p)) src labels)) :
    let g := Packed.input M k (Restart.payload p src labels extra)
    Procedure slot Δ (.conj (matchesRow (now k pol g .zero) src)
      (.conj (accepted k g) (.conj (.eq (tagCode g) labels) (.eq (fst g) (fst (M.input k p)))))) := by
  let data := Travel.pair (Generate.encode src) (Travel.pair labels extra)
  let a := Restart.payload p src labels extra
  let g := Packed.input M k a
  have e := recoverFuel (Δ := Δ) room.toSeedRoom M p data
  have r : ArithmeticRow Δ (.eq (reg k pol g .zero) (.unary (firstRow k) g)) :=
    ⟨recBase g (firstRow k) (Batch.Mixed.tick k pol),fun _ _ => trivial⟩
  have d := restoreAt (Δ := Δ) room.restoreBound (.unary (M.fuel k) p) (.unary (Packed.fuel M k) a)
    p src labels extra (reg k pol g .zero)
  exact .impElim (.impElim (.impElim d e) (.small room.wide r)) h

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
