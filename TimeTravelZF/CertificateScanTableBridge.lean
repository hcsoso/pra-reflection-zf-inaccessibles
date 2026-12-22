import TimeTravelZF.CertificateScanTableReductionTrial

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.Bridge
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan Script.Scan
open Slot (compiled peak termPeak formulaPeak)
open ScannerCode (fixedP)
variable {n m : Nat} {Δ : List (Formula n)} {S T : Slot n}
variable {p q : Program 3} {z : Term n}
set_option maxHeartbeats 500000
set_option pp.maxSteps 310

def reader (h : Program 1) : Program 2 :=
  readTable.apply₃ (.proj 0) (.proj 1) (h.apply₁ (headP.apply₁ (.proj 0)))

structure Fits (S : Slot n) : Prop where
  wide : 3 < S.arity
  branch : peak ifZero < S.arity
  left : peak (reader leftCode) < S.arity
  right : peak (reader rightCode) < S.arity
  node : peak nodeCode < S.arity

def pass (room : Fits S) (h : compiled S Δ z p) :
    compiled S Δ (ScannerCode.pass z) (TreeScan.step p) := by
  have gt := room.wide
  have i := Slot.compiled.fixed (slot := S) (Δ := Δ) (.proj (n := 2) 0)
    (show peak _ < S.arity from Nat.lt_trans (by decide : 0 < 3) gt)
  exact Slot.compiled.three gt (.fixed _ room.branch) i
    (.fixed (.zero 2) (Nat.lt_trans (by decide : 0 < 3) gt))
    (.three gt h i (.fixed _ room.left) (.fixed _ room.right))

def tableCode (room : Fits S) (h : compiled S Δ z p) :
    compiled S Δ (ScannerCode.recurse (fixedP (.zero 0))
      (ScannerCode.node (fixedP (.proj (n := 2) 1)) (ScannerCode.pass z))) (table (TreeScan.step p)) := by
  have gt := room.wide
  have eq := Slot.compiled.two (Δ := Δ) gt (.fixed _ room.node)
    (.fixed (.proj (n := 2) 1) (Nat.lt_trans (by decide : 0 < 3) gt)) (pass room h)
  unfold Slot.compiled table
  rw [Slot.recCode _ _ _ (by trivial)]
  exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) eq)

def scanCode (room : Fits S) (h : compiled S Δ z p) :
    compiled S Δ (ScannerCode.scan z) (TreeScan.scan p) :=
  .two room.wide (pass room h)
    (.fixed (.proj (n := 1) 0) (Nat.lt_trans (by decide : 0 < 3) room.wide)) (tableCode room h)

def scanEq (s : Fits S) (t : Fits T) (eq : Proof Δ (.eq (S.code p) (T.code q))) :
    Proof Δ (.eq (S.code (TreeScan.scan p)) (T.code (TreeScan.scan q))) :=
  (Proof.symmEq (scanCode s (p := p) (z := S.code p) (.refl _))).eqTrans (scanCode t eq)

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.Bridge
