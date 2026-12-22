import TimeTravelZF.CertificateSessionMinimumSeedDepthBranches
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDescent.DepthFold
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
open Translation (split lhsLt rhsLt)
open ClaimCode.Path.ArithmeticRead.Traverse (call callEq five)
variable {n : Nat} {Δ : List (Formula n)}
variable {m d x y z i t : Term n} {s f g : Program 2}
set_option maxHeartbeats 650000

open TreeScan.Travel (pair)

/-- Each template receives environment, binder depth, payload, and the
two recursive results. An unused result slot contains the payload. -/
structure Rules where
  variableAt : Program 5
  literal : Program 5
  successor : Program 5
  plus : Program 5
  times : Program 5
  same : Program 5
  less : Program 5
  atomic : Program 5
  negative : Program 5
  bothAt : Program 5
  existsAt : Program 5

namespace Rules
variable (r : Rules)

def termStep :=
  choose 0 (leaf r.variableAt) (choose 1 (leaf r.literal)
    (choose 2 (unary r.successor) (choose 3 (both r.plus) (both r.times))))
def atomStep := choose 0 (leaf r.same) (leaf r.less)
def formStep :=
  choose 0 (leaf r.atomic) (choose 1 (unary r.negative) (choose 2 (both r.bothAt) (binder r.existsAt)))

def term (m d x : Term n) := run r.termStep m d x
def atom (m d x : Term n) := run r.atomStep m d x
def form (m d x : Term n) := run r.formStep m d x

def variableAtEq (m d x : Term n) :
    Proof Δ (.eq (r.term m d (cons .zero x))
      (.app r.variableAt (five m d x x x))) :=
  close (hit _ 0 (leafEq r.variableAt r.termStep m d .zero x))

def literalEq (m d x : Term n) :
    Proof Δ (.eq (r.term m d (cons .one x))
      (.app r.literal (five m d x x x))) :=
  close (skip (i := 0) (j := 1) (by decide) _
    (hit _ 1 (leafEq r.literal r.termStep m d .one x)))

def successorEq (m d x : Term n) :
    Proof Δ (.eq (r.term m d (cons (.numeral 2) x))
      (.app r.successor (five m d x (r.term m d x) x))) :=
  close (skip (i := 0) (j := 2) (by decide) _
    (skip (i := 1) (j := 2) (by decide) _
    (hit _ 2 (unaryEq r.successor r.termStep m d (.numeral 2) x))))

def plusEq (m d x y : Term n) :
    Proof Δ (.eq (r.term m d (split (.numeral 3) x y))
      (.app r.plus (five m d (pair x y) (r.term m d x) (r.term m d y)))) :=
  close (skip (i := 0) (j := 3) (by decide) _
    (skip (i := 1) (j := 3) (by decide) _
    (skip (i := 2) (j := 3) (by decide) _
    (hit _ 3 (bothEq r.plus r.termStep m d (.numeral 3) x y)))))

def timesEq (m d x y : Term n) :
    Proof Δ (.eq (r.term m d (split (.numeral 4) x y))
      (.app r.times (five m d (pair x y) (r.term m d x) (r.term m d y)))) :=
  close (skip (i := 0) (j := 4) (by decide) _
    (skip (i := 1) (j := 4) (by decide) _
    (skip (i := 2) (j := 4) (by decide) _
    (skip (i := 3) (j := 4) (by decide) _ (bothEq r.times r.termStep m d (.numeral 4) x y)))))

def sameEq (m d x : Term n) :
    Proof Δ (.eq (r.atom m d (cons .zero x))
      (.app r.same (five m d x x x))) :=
  close (hit _ 0 (leafEq r.same r.atomStep m d .zero x))

def lessEq (m d x : Term n) :
    Proof Δ (.eq (r.atom m d (cons .one x))
      (.app r.less (five m d x x x))) :=
  close (skip (i := 0) (j := 1) (by decide) _ (leafEq r.less r.atomStep m d .one x))

def atomicEq (m d x : Term n) :
    Proof Δ (.eq (r.form m d (cons .zero x))
      (.app r.atomic (five m d x x x))) :=
  close (hit _ 0 (leafEq r.atomic r.formStep m d .zero x))

def negativeEq (m d x : Term n) :
    Proof Δ (.eq (r.form m d (cons .one x))
      (.app r.negative (five m d x (r.form m d x) x))) :=
  close (skip (i := 0) (j := 1) (by decide) _
    (hit _ 1 (unaryEq r.negative r.formStep m d .one x)))

def bothAtEq (m d x y : Term n) :
    Proof Δ (.eq (r.form m d (split (.numeral 2) x y))
      (.app r.bothAt (five m d (pair x y) (r.form m d x) (r.form m d y)))) :=
  close (skip (i := 0) (j := 2) (by decide) _
    (skip (i := 1) (j := 2) (by decide) _
    (hit _ 2 (bothEq r.bothAt r.formStep m d (.numeral 2) x y))))

def existsAtEq (m d x : Term n) :
    Proof Δ (.eq (r.form m d (cons (.numeral 3) x))
      (.app r.existsAt (five m d x (r.form m (.unary .succ d) x) x))) :=
  close (skip (i := 0) (j := 3) (by decide) _
    (skip (i := 1) (j := 3) (by decide) _
    (skip (i := 2) (j := 3) (by decide) _ (binderEq r.existsAt r.formStep m d (.numeral 3) x))))

end Rules
end TimeTravelZF.Arithmetic.Certificate.SeedDescent.DepthFold
