import TimeTravelZF.CertificateKey

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ListInduction
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
variable {n : Nat} {Δ : List (Formula n)} {w a b x y p i : Term n}

open Script.Scan (liveEq)
variable (test : Program 2)

def Base := ∀ {j : Nat} {Γ : List (Formula j)} (p : Term j),
  Proof Γ (.eq (.binary test .zero p) .one)
def Step := ∀ {j : Nat} {Γ : List (Formula j)} (x y p : Term j),
  Proof Γ (.eq (.binary test y p) .one) → Proof Γ (.eq (.binary test (cons x y) p) .one)

def localStep (start : Base test) (next : Step test) : Prefix.Step (Descent.normalize test) := by
  intro j Γ i t h
  apply Descent.give
  refine TreeScan.Orient.split (.eq i .zero) ?_ ?_
  · exact (mapTwo test (.logical (.premise .zero)) (.refl t)).eqTrans (start t)
  · let E := (Formula.eq i .zero).neg
    let l := Term.unary .leftCode (.unary .pred i)
    let r := Term.unary .rightCode (.unary .pred i)
    have e : Proof (E :: Γ) (.eq (cons l r) i) := PairRange.nonempty (.logical (.premise .zero))
    have lt := TreeScan.replaceBound e (.refl _) (rightBound l r)
    have ih := Descent.take (Prefix.get _ (PRA.under E h) lt)
    exact (mapTwo test e.symmEq (.refl t)).eqTrans (next l r t ih)

def run (start : Base test) (next : Step test) (xs p : Term n) :
    Proof Δ (.eq (.binary test xs p) .one) :=
  Descent.take (Prefix.run _ (localStep test start next) xs p)

end TimeTravelZF.Arithmetic.Certificate.ListInduction