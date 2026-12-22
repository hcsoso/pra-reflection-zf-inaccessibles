import TimeTravelZF.CertificateSessionMinimumSeedSwitchRule

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 520000

namespace Session
variable {D : Session}

namespace PhysicalLaunch
variable {d : Nat}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric
open ScanTable.FixedLookup.NumberGate (fires combine evaluateGate off toGate quiet)
set_option maxRecDepth 8192
set_option pp.maxSteps 150


open ScanTable.FixedLookup.NumberGate (args)


open ScanTable.FixedLookup
namespace Switch

namespace Code
open Arithmetic.Certificate
open ScannerCode (fixedP)
open Slot (compiled peak peaks)
open TreeScan.Travel.Inputs
variable {S : Slot n} {x y z w : Term n} {p r t : Program 2} {q f h a : Program 3}

def ctxAt := Test.code (Formula.eq (TreeScan.ctx (.var (n := 2) 0)) (.var 1))
def leftAt := Test.term (TreeScan.lhs (.var (n := 2) 0))
def rightAt := Test.term (TreeScan.rhs (.var (n := 2) 0))
def firstAt := Test.term (Read.subject (.var (n := 1) 0))
def secondAt := Test.term (Read.context (.var (n := 1) 0))

structure Room (S : Slot n) : Prop where
  scan : ScanTable.LaunchCode.Plain S
  ctx : peak ctxAt < S.arity
  left : peak leftAt < S.arity
  right : peak rightAt < S.arity
  first : peak firstAt < S.arity
  second : peak secondAt < S.arity
  response : peaks Response.selectors < S.arity
  large : 11 < S.arity

def capacity : Capacity Room := by derive_capacity

def boolAt (gt : 3 < S.arity) (l : compiled S Δ x p) (r₁ : compiled S Δ y r)
    (t₁ : compiled S Δ z t) : compiled S Δ (GateCode.select 2 x y z) (ifOne p r t) :=
  .less gt l (.fixed (constNat 2 1) (Nat.lt_of_lt_of_le (by decide : peak (constNat 2 1) < 4) gt))
    t₁ (.less gt l (.fixed (constNat 2 2) (Nat.lt_of_lt_of_le
      (by decide : peak (constNat 2 2) < 4) gt)) r₁ t₁)

def bit (gt : 3 < S.arity) (l : compiled S Δ x p) (r₁ : compiled S Δ y r) :
    compiled S Δ (MenuGate.both 2 x y) (andP p r) :=
  boolAt gt l r₁ (.fixed (constNat 2 0) (Nat.lt_of_lt_of_le (by decide : peak (constNat 2 0) < 4) gt))

def equal (gt : 3 < S.arity) (l : compiled S Δ x p) (r₁ : compiled S Δ y r) :
    compiled S Δ (MenuGate.equal 2 x y) (equalP p r) := by
  have b : compiled S Δ (fixedP (constNat 2 0)) (constNat 2 0) :=
    .fixed _ (Nat.lt_of_lt_of_le (by decide : peak (constNat 2 0) < 4) gt)
  exact .less gt l r₁ b (.less gt r₁ l b (.fixed (constNat 2 1)
    (Nat.lt_of_lt_of_le (by decide : peak (constNat 2 1) < 4) gt)))

def keyAt (s e : Term n) :=
  let tree := ScannerCode.scan s
  let v := GateCode.threeArgs e (fixedP (.proj (n := 2) 0))
    (PathCode.unary tree (fixedP leftAt)) (PathCode.unary tree (fixedP rightAt))
  MenuGate.both 2 (fixedP ctxAt) (MenuGate.equal 2 v (fixedP (Test.term (.one (n := 2)))))

def keyCode (room : Room S) (a₀ : compiled S Δ x q) (b₀ : compiled S Δ y f) :
    compiled S Δ (keyAt x y) (key q f) := by
  have gt := room.scan.scan.wide
  have tree := ScanTable.Bridge.scanCode room.scan.scan a₀
  have v := Slot.compiled.three gt b₀
    (.fixed (.proj (n := 2) 0) (Nat.lt_trans (by decide : 0 < 3) gt))
    (.one gt tree (.fixed leftAt room.left)) (.one gt tree (.fixed rightAt room.right))
  exact bit gt (.fixed ctxAt room.ctx) (equal gt v (.fixed (Test.term (.one (n := 2)))
    (Nat.lt_of_lt_of_le (by decide : peak (Test.term (.one (n := 2))) < 4) gt)))

def activeAt (s e v : Term n) :=
  MenuGate.both 2 (keyAt s v) (GateCode.select 2 (keyAt s e)
    (fixedP (constNat 2 0)) (fixedP (constNat 2 1)))

def activeCode (room : Room S) (a₀ : compiled S Δ x q) (b₀ : compiled S Δ y f)
    (c₀ : compiled S Δ z h) : compiled S Δ (activeAt x y z) (active q f h) := by
  have gt := room.scan.scan.wide
  exact bit gt (keyCode room a₀ c₀) (boolAt gt (keyCode room a₀ b₀)
    (.fixed (constNat 2 0) (Nat.lt_of_lt_of_le (by decide : peak (constNat 2 0) < 4) gt))
    (.fixed (constNat 2 1) (Nat.lt_of_lt_of_le (by decide : peak (constNat 2 1) < 4) gt)))

def gateAt (e : Term n) := PathCode.binary e (fixedP firstAt) (fixedP secondAt)

def gateCode (room : Room S) (a₀ : compiled S Δ x p) :
    compiled S Δ (gateAt x) (Menu.gate p) :=
  .two room.scan.scan.wide a₀ (.fixed _ room.first) (.fixed _ room.second)

def responseAt (e : Term n) :=
  Fuel.compose (.numeral 11)
    (PathCode.binary e (fixedP (.proj (n := 11) 4)) (fixedP (.proj (n := 11) 6)))
    (.numeral (Certificate.args Response.selectors))

def responseCode (room : Room S) (a₀ : compiled S Δ x p) :
    compiled S Δ (responseAt x) (Menu.test p) := by
  have gt := room.scan.scan.wide
  exact .compose room.large (.two gt a₀
    (.fixed (.proj (n := 11) 4) (Nat.lt_trans (by decide : 0 < 3) gt))
    (.fixed (.proj (n := 11) 6) (Nat.lt_trans (by decide : 0 < 3) gt)))
    (S.unchanged Response.selectors room.response)

def selected (s e g t : Term n) :=
  GateCode.select 3 (responseAt (keyAt s e)) g t

def selectedCode (room : Room S) (a₀ : compiled S Δ x q) (b₀ : compiled S Δ y f)
    (c₀ : compiled S Δ z h) (d₀ : compiled S Δ w a) :
    compiled S Δ (selected x y z w) (choose q f h a) :=
  .selectThree room.scan.scan.wide (responseCode room (keyCode room a₀ b₀)) c₀ d₀

end Code

end Switch
end PhysicalLaunch
end Session
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
