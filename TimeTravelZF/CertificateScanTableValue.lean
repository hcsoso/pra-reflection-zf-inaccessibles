import TimeTravelZF.CertificateScanTableBridge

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

open Pattern (Slots)

def app {j : Nat} {a b : Program j} (σ : Fin m → Term n) {xs ys : Fin j → Term m}
    (e : Proof Δ (.eq (S.code a) (T.code b)))
    (h : ∀ i, Proof Δ (.eq (S.expr σ (xs i)) (T.expr σ (ys i)))) :
    Proof Δ (.eq (S.expr σ (.app a xs)) (T.expr σ (.app b ys))) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode e
    (Slot.argsEq (xs := fun i => S.expr σ (xs i)) (ys := fun i => T.expr σ (ys i)) h)))

def unchanged (σ : Fin m → Term n) (x : Term m) (a : termPeak x < S.arity)
    (b : termPeak x < T.arity) : Proof Δ (.eq (S.expr σ x) (T.expr σ x)) :=
  (S.staticTerm σ x a).symmEq.eqTrans (T.staticTerm σ x b)

def unary (σ : Fin m → Term n) {a b : Program 1} {x : Term m}
    (e : Proof Δ (.eq (S.code a) (T.code b)))
    (u : Proof Δ (.eq (S.expr σ x) (T.expr σ x))) :
    Proof Δ (.eq (S.expr σ (.unary a x)) (T.expr σ (.unary b x))) := by
  apply app σ e
  intro i
  cases i using Fin.cases with
  | zero => exact u
  | succ i => exact Fin.elim0 i

structure NodeFits (S : Slot n) (x g : Term m) : Prop extends Fits S where
  nodeTerm : termPeak x < S.arity
  leftTerm : termPeak (TreeScan.lhs x) < S.arity
  rightTerm : termPeak (TreeScan.rhs x) < S.arity
  context : formulaPeak (.eq (TreeScan.ctx x) g) < S.arity

variable {x g : Term m}

def valueEq (σ : Fin m → Term n) (s : NodeFits S x g) (t : NodeFits T x g)
    {a b : Program 3} (test : Proof Δ (.eq (S.code a) (T.code b)))
    (e : Proof Δ (.eq (S.code p) (T.code q))) :
    Proof Δ (.eq (S.expr σ (branchValue a p x)) (T.expr σ (branchValue b q x))) := by
  have scans := scanEq s.toFits t.toFits e
  apply app σ test
  intro i
  cases i using Fin.cases with
  | zero => exact unchanged σ x s.nodeTerm t.nodeTerm
  | succ i =>
    cases i using Fin.cases with
    | zero => exact unary σ scans (unchanged σ _ s.leftTerm t.leftTerm)
    | succ i =>
      cases i using Fin.cases with
      | zero => exact unary σ scans (unchanged σ _ s.rightTerm t.rightTerm)
      | succ i => exact Fin.elim0 i

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.Bridge
