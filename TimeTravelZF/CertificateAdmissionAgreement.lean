import TimeTravelZF.CertificateAdmissionProcedure

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Admission.Verify
open Program Stopping Coding PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open TreeScan.Travel.Inputs
open TreeScan.Travel.Funding (required)
open Archive.Links (sourceF)
open Parameter.Gates
open Template (Row)
variable {n : Nat} {Γ : List (Formula n)} {S : Slot 2}
variable {p q : Program 1} {t x y z : Term n}
set_option maxHeartbeats 1200000

open Slot (compiled peak)
open Slot.compiled (one two fixed)
variable {Δ : List (Formula 2)} {a b c : Term 2} {u : Program 1}

structure Room (S : Slot 2) : Prop where
  wide : 3 < S.arity
  late : peak (Test.code (Frozen.late (.var (n := 1) 0))) < S.arity
  price : peak Frozen.arithmeticTest < S.arity
  cost : peak (Test.term amount) < S.arity
  lateForm : Slot.formulaPeak (Frozen.late (.var (n := 1) 0)) < S.arity
  dollar : Slot.termPeak amount < S.arity
  truth : peak (Test.term (.one (n := 1))) < S.arity

def capacity : Capacity Room := by derive_capacity

def chooseCode (gt : 3 < S.arity) (r : compiled S Δ a p)
    (s : compiled S Δ b q) (v : compiled S Δ c u) :
    compiled S Δ (GateCode.select 1 a b c) (ifOne p q u) :=
  Slot.compiled.less gt r (fixed (constNat 1 1) (Nat.lt_of_lt_of_le
    (by decide : peak (constNat 1 1) < 4) gt)) v
    (Slot.compiled.less gt r (fixed (constNat 1 2) (Nat.lt_of_lt_of_le
      (by decide : peak (constNat 1 2) < 4) gt)) s v)

def meetCode (gt : 3 < S.arity) (r : compiled S Δ a p) (s : compiled S Δ b q) :
    compiled S Δ (meetP a b) (andP p q) :=
  chooseCode gt r s (fixed (constNat 1 0) (Nat.lt_of_lt_of_le
    (by decide : peak (constNat 1 0) < 4) gt))

def compareCode (gt : 3 < S.arity) (r : compiled S Δ a p) (s : compiled S Δ b q) :
    compiled S Δ (compareP a b) (equalP p q) := by
  have z : compiled S Δ (litP (constNat 1 0)) (constNat 1 0) :=
    fixed _ (Nat.lt_of_lt_of_le (by decide : peak (constNat 1 0) < 4) gt)
  exact Slot.compiled.less gt r s z (Slot.compiled.less gt s r z
    (fixed (constNat 1 1) (Nat.lt_of_lt_of_le (by decide : peak (constNat 1 1) < 4) gt)))

def budgetGate (a : Term 2) :=
  meetP (litP Frozen.arithmeticTest) (lowerP a (litP (Test.term amount)))
def gateAt (x a : Term 2) := GateCode.select 1 x x (extra (budgetGate a))

def checkCode (h : Room S) (r : compiled S Δ b p) :
    compiled S Δ (budgetGate b) (check p) := by
  have v : compiled S Δ (litP (Test.term amount)) (Test.term amount) := fixed _ h.cost
  have d := two h.wide (fixed .sub (Nat.lt_of_lt_of_le (by decide : peak .sub < 4) h.wide)) r v
  have l := two h.wide (fixed .add (Nat.lt_of_lt_of_le (by decide : peak .add < 4) h.wide)) v d
  exact meetCode h.wide (fixed _ h.price) (compareCode h.wide l r)

def extraCode (h : Room S) (r : compiled S Δ a p) :
    compiled S Δ (extra a) (Test.code (Frozen.added p (.var (n := 1) 0))) := by
  have v := one h.wide r (fixed (.proj (n := 1) 0)
    (Nat.lt_of_lt_of_le (by decide : peak (.proj (n := 1) 0) < 4) h.wide))
  exact meetCode h.wide (fixed _ h.late) (compareCode h.wide v (fixed _ h.truth))

def acceptCode (h : Room S) (r : compiled S Δ b p) (s : compiled S Δ a q) :
    compiled S Δ (gateAt a b) (accept q p) :=
  chooseCode h.wide s s (extraCode h (checkCode h r))

end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
