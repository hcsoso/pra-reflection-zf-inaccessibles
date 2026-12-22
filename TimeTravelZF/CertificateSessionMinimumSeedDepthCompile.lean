import TimeTravelZF.CertificateSessionMinimumSeedDepthContract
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
open Bounds (inTerm inAtom inForm)
namespace Contract
variable {c : Contract} {b : Blueprint}

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
def Cases.laws (h : c.Cases b) : (c.tests b).Laws where
  variableAt := by
    intro j Γ m d x u
    have a := PRA.Specialize.closed (Δ := Γ)
      (six m d x x x x) h.variableAt
    simp only [clause,Formula.subst,Check.sub,inTerm,inForm,inAtom,Bounds.valid,Bounds.fitsWidth,
      Script.Scan.nonzeroTerm,Script.Scan.scopeValue,Formula.neg,room,TreeScan.Travel.fst,lower,split,
      TreeScan.Travel.pair,cons,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,
      Term.subst_one,Pattern.substNum] at a
    have e := (b.rules.variableAtEq (Δ := Γ) m d x).eqTrans
      (singleEq b.variableAt m d x x x)
    exact c.term.encode e (a.impElim u)
  literal := by
    intro j Γ m d x u
    have a := PRA.Specialize.closed (Δ := Γ)
      (six m d x x x x) h.literal
    simp only [clause,Formula.subst,Check.sub,inTerm,inForm,inAtom,Bounds.valid,Bounds.fitsWidth,
      Script.Scan.nonzeroTerm,Script.Scan.scopeValue,Formula.neg,room,TreeScan.Travel.fst,lower,split,
      TreeScan.Travel.pair,cons,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,
      Term.subst_one,Pattern.substNum] at a
    have e := (b.rules.literalEq (Δ := Γ) m d x).eqTrans
      (singleEq b.literal m d x x x)
    exact c.term.encode e (a.impElim u)
  successor := by
    intro j Γ m d x u l
    have a := PRA.Specialize.closed (Δ := Γ)
      (six m d x x (b.rules.term m d x) x) h.successor
    simp only [clause,Formula.subst,Check.sub,inTerm,inForm,inAtom,Bounds.valid,Bounds.fitsWidth,
      Script.Scan.nonzeroTerm,Script.Scan.scopeValue,Formula.neg,room,TreeScan.Travel.fst,lower,split,
      TreeScan.Travel.pair,cons,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,
      Term.subst_one,Pattern.substNum] at a
    have e := (b.rules.successorEq (Δ := Γ) m d x).eqTrans
      (singleEq b.successor m d x (b.rules.term m d x) x)
    exact c.term.encode e (a.impElim (.conjIntro u (c.term.decode l)))
  plus := by
    intro j Γ m d x y u v l r
    have a := PRA.Specialize.closed (Δ := Γ)
      (six m d x y (b.rules.term m d x) (b.rules.term m d y)) h.plus
    simp only [clause,Formula.subst,Check.sub,inTerm,inForm,inAtom,Bounds.valid,Bounds.fitsWidth,
      Script.Scan.nonzeroTerm,Script.Scan.scopeValue,Formula.neg,room,TreeScan.Travel.fst,lower,split,
      TreeScan.Travel.pair,cons,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,
      Term.subst_one,Pattern.substNum] at a
    have e := (b.rules.plusEq (Δ := Γ) m d x y).eqTrans
      (doubleEq b.plus m d x y (b.rules.term m d x) (b.rules.term m d y))
    exact c.term.encode e (a.impElim (.conjIntro u (.conjIntro v (.conjIntro (c.term.decode l) (c.term.decode r)))))
  times := by
    intro j Γ m d x y u v l r
    have a := PRA.Specialize.closed (Δ := Γ)
      (six m d x y (b.rules.term m d x) (b.rules.term m d y)) h.times
    simp only [clause,Formula.subst,Check.sub,inTerm,inForm,inAtom,Bounds.valid,Bounds.fitsWidth,
      Script.Scan.nonzeroTerm,Script.Scan.scopeValue,Formula.neg,room,TreeScan.Travel.fst,lower,split,
      TreeScan.Travel.pair,cons,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,
      Term.subst_one,Pattern.substNum] at a
    have e := (b.rules.timesEq (Δ := Γ) m d x y).eqTrans
      (doubleEq b.times m d x y (b.rules.term m d x) (b.rules.term m d y))
    exact c.term.encode e (a.impElim (.conjIntro u (.conjIntro v (.conjIntro (c.term.decode l) (c.term.decode r)))))
  same := by
    intro j Γ m d x y u v l r
    have a := PRA.Specialize.closed (Δ := Γ)
      (six m d x y (b.rules.term m d x) (b.rules.term m d y)) h.same
    simp only [clause,Formula.subst,Check.sub,inTerm,inForm,inAtom,Bounds.valid,Bounds.fitsWidth,
      Script.Scan.nonzeroTerm,Script.Scan.scopeValue,Formula.neg,room,TreeScan.Travel.fst,lower,split,
      TreeScan.Travel.pair,cons,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,
      Term.subst_one,Pattern.substNum] at a
    have e := (b.rules.sameEq (Δ := Γ) m d (pair x y)).eqTrans
      (relationEq b.same b.rules.termStep m d x y)
    exact c.atom.encode e (a.impElim (.conjIntro u (.conjIntro v (.conjIntro (c.term.decode l) (c.term.decode r)))))
  less := by
    intro j Γ m d x y u v l r
    have a := PRA.Specialize.closed (Δ := Γ)
      (six m d x y (b.rules.term m d x) (b.rules.term m d y)) h.less
    simp only [clause,Formula.subst,Check.sub,inTerm,inForm,inAtom,Bounds.valid,Bounds.fitsWidth,
      Script.Scan.nonzeroTerm,Script.Scan.scopeValue,Formula.neg,room,TreeScan.Travel.fst,lower,split,
      TreeScan.Travel.pair,cons,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,
      Term.subst_one,Pattern.substNum] at a
    have e := (b.rules.lessEq (Δ := Γ) m d (pair x y)).eqTrans
      (relationEq b.less b.rules.termStep m d x y)
    exact c.atom.encode e (a.impElim (.conjIntro u (.conjIntro v (.conjIntro (c.term.decode l) (c.term.decode r)))))
  atomic := by
    intro j Γ m d x u l
    have a := PRA.Specialize.closed (Δ := Γ)
      (six m d x x (b.rules.atom m d x) x) h.atomic
    simp only [clause,Formula.subst,Check.sub,inTerm,inForm,inAtom,Bounds.valid,Bounds.fitsWidth,
      Script.Scan.nonzeroTerm,Script.Scan.scopeValue,Formula.neg,room,TreeScan.Travel.fst,lower,split,
      TreeScan.Travel.pair,cons,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,
      Term.subst_one,Pattern.substNum] at a
    have e := (b.rules.atomicEq (Δ := Γ) m d x).eqTrans
      (inputAtomEq b.atomic b.rules.atomStep m d x)
    exact c.form.encode e (a.impElim (.conjIntro u (c.atom.decode l)))
  negative := by
    intro j Γ m d x u l
    have a := PRA.Specialize.closed (Δ := Γ)
      (six m d x x (b.rules.form m d x) x) h.negative
    simp only [clause,Formula.subst,Check.sub,inTerm,inForm,inAtom,Bounds.valid,Bounds.fitsWidth,
      Script.Scan.nonzeroTerm,Script.Scan.scopeValue,Formula.neg,room,TreeScan.Travel.fst,lower,split,
      TreeScan.Travel.pair,cons,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,
      Term.subst_one,Pattern.substNum] at a
    have e := (b.rules.negativeEq (Δ := Γ) m d x).eqTrans
      (singleEq b.negative m d x (b.rules.form m d x) x)
    exact c.form.encode e (a.impElim (.conjIntro u (c.form.decode l)))
  both := by
    intro j Γ m d x y u v l r
    have a := PRA.Specialize.closed (Δ := Γ)
      (six m d x y (b.rules.form m d x) (b.rules.form m d y)) h.bothAt
    simp only [clause,Formula.subst,Check.sub,inTerm,inForm,inAtom,Bounds.valid,Bounds.fitsWidth,
      Script.Scan.nonzeroTerm,Script.Scan.scopeValue,Formula.neg,room,TreeScan.Travel.fst,lower,split,
      TreeScan.Travel.pair,cons,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,
      Term.subst_one,Pattern.substNum] at a
    have e := (b.rules.bothAtEq (Δ := Γ) m d x y).eqTrans
      (doubleEq b.bothAt m d x y (b.rules.form m d x) (b.rules.form m d y))
    exact c.form.encode e (a.impElim (.conjIntro u (.conjIntro v (.conjIntro (c.form.decode l) (c.form.decode r)))))
  binder := by
    intro j Γ m d x u l
    have a := PRA.Specialize.closed (Δ := Γ)
      (six m d x x (b.rules.form m (.unary .succ d) x) x) h.existsAt
    simp only [clause,Formula.subst,Check.sub,inTerm,inForm,inAtom,Bounds.valid,Bounds.fitsWidth,
      Script.Scan.nonzeroTerm,Script.Scan.scopeValue,Formula.neg,room,TreeScan.Travel.fst,lower,split,
      TreeScan.Travel.pair,cons,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,
      Term.subst_one,Pattern.substNum] at a
    have e := (b.rules.existsAtEq (Δ := Γ) m d x).eqTrans
      (singleEq b.existsAt m d x (b.rules.form m (.unary .succ d) x) x)
    exact c.form.encode e (a.impElim (.conjIntro u (c.form.decode l)))

def Cases.produce (h : c.Cases b) (extra : Term n) (ok : Proof Δ (Uniform.admissible m x)) :
    Proof Δ (c.form.accepts (pair m extra) .zero x (b.rules.form (pair m extra) .zero x)) :=
  c.form.decode (h.laws.accepted extra ok)

end Contract
end TimeTravelZF.Arithmetic.Certificate.SeedDescent.DepthFold
