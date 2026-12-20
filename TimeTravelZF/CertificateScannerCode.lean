import TimeTravelZF.CertificatePathTable

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ScannerCode
open PathCode
open Program Stopping Coding PRLogic
open Aux Aux.Replay Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Lowering
open Inaccessible.Induction.Transfer
open TreeScan.Library (paths follow stepP)

open Pattern (eval consEval numeralEval)
open Scan (cons)

open GateCode (app threeArgs threeArgsEq)
variable {n m : Nat} {ρ : Fin n → Nat} {x y z : Term n} {a b c : Program m}

def recurse (x y : Term n) := cons (.numeral 4) (cons x y)
theorem recurseEq {u : Program m} {v : Program (m+2)}
    (hx : Pattern.eval ρ x = program u) (hy : Pattern.eval ρ y = program v) :
    Pattern.eval ρ (recurse x y) = program (.recNat u v) := by
  rw [recurse,consEval,numeralEval,consEval,hx,hy,program]

def node (x y : Term n) := binary (.numeral (program nodeCode)) x y
def pair (x y : Term n) := binary (.numeral (program pairCode)) x y

theorem nodeEq (hx : Pattern.eval ρ x = program a) (hy : Pattern.eval ρ y = program b) :
    Pattern.eval ρ (node x y) = program (nodeCode.apply₂ a b) :=
  binaryEq (numeralEval _ _) hx hy
theorem pairEq (hx : Pattern.eval ρ x = program a) (hy : Pattern.eval ρ y = program b) :
    Pattern.eval ρ (pair x y) = program (pairCode.apply₂ a b) :=
  binaryEq (numeralEval _ _) hx hy

def fixedP (f : Program m) : Term n := .numeral (program f)
theorem fixedEq (f : Program m) : Pattern.eval ρ (fixedP f) = program f := numeralEval _ _

def pass (x : Term n) :=
  let i : Program 2 := .proj 0
  let read := fun p : Program 1 => readTable.apply₃ i (.proj 1) (p.apply₁ (headP.apply₁ i))
  branch (fixedP i) (fixedP (.zero 2))
    (threeArgs x (fixedP i) (fixedP (read leftCode)) (fixedP (read rightCode)))

theorem passEq {u : Program 3} (h : Pattern.eval ρ x = program u) :
    Pattern.eval ρ (pass x) = program (TreeScan.step u) :=
  branchEq (fixedEq _) (fixedEq _) (threeArgsEq h (fixedEq _) (fixedEq _) (fixedEq _))

def scan (x : Term n) :=
  let s := pass x
  let p := recurse (fixedP (.zero 0)) (node (fixedP (.proj (n := 2) 1)) s)
  binary s (fixedP (.proj (n := 1) 0)) p

theorem scanEq {u : Program 3} (h : Pattern.eval ρ x = program u) :
    Pattern.eval ρ (scan x) = program (TreeScan.scan u) :=
  binaryEq (passEq h) (fixedEq _)
    (recurseEq (fixedEq _) (nodeEq (fixedEq _) (passEq h)))

def old (x : Term n) := unary (scan x) (fixedP (.proj (n := 3) 0))
theorem oldEq {u : Program 3} (h : Pattern.eval ρ x = program u) :
    Pattern.eval ρ (old x) = program (Index.legacy u) :=
  unaryEq (scanEq h) (fixedEq _)

def shared (x y : Term n) :=
  either 3 (old (either 3 (old x) (fixedP (Index.lookup Index.entries)))) (PathCode.table y)

theorem sharedEq {q : Program 3} (b : Book) (hx : Pattern.eval ρ x = program q)
    (hy : Pattern.eval ρ y = program (Source.Quote.addr b.closed.proof [b.bad])) :
    Pattern.eval ρ (shared x y) = program (Volume.shared b q) :=
  eitherEq (oldEq (eitherEq (oldEq hx) (fixedEq _))) (tableEq b hy)

def closed (x y : Term n) :=
  let zero := fixedP (.zero 3)
  let one := fixedP (constNat 3 1)
  let ctx := fixedP TreeScan.contextP
  let f := binary x zero zero
  let child := start y
  let op := node one (node f zero)
  PathCode.guard 3 (fixedP TreeScan.current)
    (node (pair one (pair op ctx)) (pair child zero))
    (binary (fixedP contextMember) ctx f)

theorem closedEq (b : Book) (hx : Pattern.eval ρ x = program (Source.Quote.form b.bad))
    (hy : Pattern.eval ρ y = program (Source.Quote.addr b.closed.proof [b.bad])) :
    Pattern.eval ρ (closed x y) = program (TreeScan.ClosedUse.rule b.closed) := by
  have u := binaryEq hx (fixedEq (ρ := ρ) (.zero 3)) (fixedEq (ρ := ρ) (.zero 3))
  exact guardEq (fixedEq _)
    (nodeEq (pairEq (fixedEq _) (pairEq (nodeEq (fixedEq _) (nodeEq u (fixedEq _))) (fixedEq _)))
      (pairEq (startEq hy) (fixedEq _)))
    (binaryEq (fixedEq _) (fixedEq _) u)

end TimeTravelZF.Arithmetic.Certificate.ScannerCode