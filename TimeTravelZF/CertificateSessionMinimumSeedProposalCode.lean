import TimeTravelZF.CertificateSessionMinimumSeedScannerJoint

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open TreeScan
open Slot (compiled peak)
open ScannerCode (fixedP)
variable {n : Nat} {Δ : List (Formula n)} {S : Slot n}
variable {x y z : Term n} {p q r : Program 3}
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
set_option pp.maxSteps 180

def bookPeak : List Book → Nat
  | [] => 0
  | b :: bs => max (peak (TreeScan.ClosedUse.rule b.closed)) (bookPeak bs)

structure Plain (S : Slot n) : Prop where
  scan : Bridge.Fits S
  sub : peak .sub < S.arity
  top : peak (constNat 3 1) < S.arity
  lookup : peak (Index.lookup Index.entries) < S.arity
  witness : peak TreeScan.witnessRule < S.arity
  unpack : peak TreeScan.unpackRule < S.arity
  keep : peak (TreeScan.Keep.rule 2) < S.arity
  successor : peak (Literal.rule Literal.successorBody) < S.arity
  inst : peak TreeScan.Inst.rule < S.arity
  split : peak splitRule < S.arity
  cut : peak cutRule < S.arity
  clash : peak clashRule < S.arity
  books : bookPeak transferBooks < S.arity

def capacity : Capacity Plain := by derive_capacity

def branch (room : Plain S) (a : compiled S Δ x p) (b : compiled S Δ y q)
    (c : compiled S Δ z r) : compiled S Δ (PathCode.branch x y z) (ifZero.apply₃ p q r) :=
  .three room.scan.wide (.fixed _ room.scan.branch) a b c

def guard (room : Plain S) (a : compiled S Δ x p) (b : compiled S Δ y q)
    (c : compiled S Δ z r) : compiled S Δ (PathCode.guard 3 x y z) (Internal.gate p q r) := by
  have gt := room.scan.wide
  have e := Slot.compiled.fixed (slot := S) (Δ := Δ) (.zero 3)
    (Nat.lt_trans (by decide : 0 < 3) gt)
  exact branch room (.two gt (.fixed _ room.sub) a b)
    (branch room (.two gt (.fixed _ room.sub) b a) c e) e

def either (room : Plain S) (a : compiled S Δ x p) (b : compiled S Δ y q) :
    compiled S Δ (PathCode.either 3 x y) (TreeScan.eitherP p q) :=
  branch room (guard room a (.fixed _ room.top) (.fixed _ room.top)) b (.fixed _ room.top)

def books (room : Plain S) (a : compiled S Δ x p) (bs : List Book)
    (cap : bookPeak bs < S.arity) :
    compiled S Δ (ScannerCode.includeBooks x bs) (Inaccessible.Induction.Transfer.extend p bs) := by
  match bs with
  | [] => exact a
  | b :: bs =>
    rw [bookPeak] at cap
    exact either room (.fixed _ (Nat.max_lt.mp cap).1) (books room a bs (Nat.max_lt.mp cap).2)

def basics (room : Plain S) (a : compiled S Δ x p) :
    compiled S Δ (ScannerCode.basics x) (Reader.basic p) :=
  either room (.fixed _ room.witness)
    (either room (.fixed _ room.unpack) (either room (.fixed _ room.keep) a))

def literals (room : Plain S) (a : compiled S Δ x p) :
    compiled S Δ (ScannerCode.literals x) (Literal.steps p) :=
  either room (.fixed _ room.successor)
    (either room (.fixed _ room.inst) (either room (.fixed _ room.split)
    (either room (.fixed _ room.cut) (either room (.fixed _ room.clash) a))))

def scanner (room : Plain S) (a : compiled S Δ x p) :
    compiled S Δ (ScannerCode.scanner x) (Reader.scanner p) :=
  books room (literals room (basics room a)) transferBooks room.books

def old (room : Plain S) (a : compiled S Δ x p) :
    compiled S Δ (ScannerCode.old x) (Index.legacy p) :=
  .one room.scan.wide (Bridge.scanCode room.scan a)
    (.fixed (.proj (n := 3) 0) (Nat.lt_trans (by decide : 0 < 3) room.scan.wide))

def full (room : Plain S) (a : compiled S Δ x p) (b : compiled S Δ (PathCode.table y) q) :
    compiled S Δ (ScannerCode.shared (ScannerCode.scanner x) y) (FixedBook.full p q) :=
  either room (old room (either room (old room (scanner room a)) (.fixed _ room.lookup))) b

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
