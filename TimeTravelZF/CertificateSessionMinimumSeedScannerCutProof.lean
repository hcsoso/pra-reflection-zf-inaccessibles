import TimeTravelZF.CertificateSessionMinimumSeedScannerCutGeometry
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Coding Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open TreeScan (provesAt cutCell push deniedCtx cutRule)
open Script.Scan (nonzeroTerm liveEq)
open ScanTable
open Template (Row)
open Dynamic.Session.UnaryRead (evaluate)
namespace Cut
variable {S : Slot 2} {q : Program 3} {a b g l t x : Term n}

def pass (q : Program 3) :=
  Formula.eq (.ternary q staticCell .one .one) .one

def law (q : Program 3) :=
  Formula.imp (provesAt q (.var 2) leftCtx)
    (.imp (provesAt q (.var 3) rightCtx)
      (.imp (.imp (pass cutRule) (pass q)) (provesAt q staticCell (.var 1))))

def derive (r : Fits S) (q : Program 3) : Procedure S [] (law q) := by
  let Ξ := Formula.imp (pass cutRule) (pass q) :: provesAt q (.var 3) rightCtx ::
    provesAt q (.var 2) leftCtx :: []
  have l := recover r (q := q) (x := .var 2) (g := leftCtx) (Δ := Ξ)
    (.logical (.premise (.succ (.succ .zero))))
  have t := recover r (q := q) (x := .var 3) (g := rightCtx) (Δ := Ξ)
    (.logical (.premise (.succ .zero)))
  have h : Procedure S Ξ (.imp (pass cutRule) (pass q)) := .logical (.premise .zero)
  have v : Procedure S Ξ fixedLaw := fixedAt r
  have gt := r.space.wide
  have h1 := v.conjRight.conjRight
  have h2 := h1.conjRight
  have hit := h.impElim ((h2.conjRight.impElim l.conjLeft).impElim t.conjLeft)
  have left := Procedure.chainEq gt (Procedure.unary gt (TreeScan.scan q) h1.conjLeft) l.conjRight
  have right := Procedure.chainEq gt (Procedure.unary gt (TreeScan.scan q) h2.conjLeft) t.conjRight
  have ok := Procedure.chainEq gt (openScan r.space q staticCell v.conjLeft)
    (Procedure.chainEq gt (both gt q staticCell left right) hit)
  exact .impIntro (.impIntro (.impIntro (enterScan gt v.conjRight.conjLeft ok)))
end Cut
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
