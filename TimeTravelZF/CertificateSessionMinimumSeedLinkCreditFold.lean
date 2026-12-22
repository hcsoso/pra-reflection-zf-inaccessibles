import TimeTravelZF.CertificateSessionMinimumSeedLinkCreditFoldVerified

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.Root.Scope
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs TreeScan.Travel.Agreement.ProofTree
open ClaimCode.Path.ArithmeticRead
open Logic.RootFold (run certify)
open Bounds (inForm)
variable {n : Nat} {Δ : List (Formula n)}
set_option maxHeartbeats 600000

def codes (atoms : Atoms) (back : Bool) :=
  Test.term (run atoms back (.var (n := 4) 0) (.var 1) (.var 2) (.var 3))

def emission (atoms : Atoms) (back : Bool) (m g d a : Term n) :
    Proof Δ (.eq (emit (codes atoms) back m g d a) (run atoms back m g d a)) := by
  let σ : Fin 4 → Term n := Fin.cases m (Fin.cases g (Scan.slots d a))
  have h := Test.termEq (Δ := Δ) σ (run atoms back (.var 0) (.var 1) (.var 2) (.var 3))
  cases back <;>
    simp only [run,PathFold.Engine.run,PathFold.Engine.size,Path.run,Path.runAt,Path.addr,
      Path.radius,Path.limit,Bool.false_eq_true,ite_false,ite_true,TreeScan.Travel.plus,TreeScan.Travel.pair,Logic.Machine.pack,Traverse.pack,
      Logic.Atomic.tag,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
      Term.subst] at h <;> exact h

def prove (atoms : Atoms) (back : Bool) (m g d : Term n) {a : Term n}
    (h : Proof Δ (inForm (Descent.room m d) a)) :
    Proof Δ (correct back m g d a (emit (codes atoms) back m g d a)) :=
  Logic.invCode (emission atoms back m g d a) (certify atoms back m g d h)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.Root.Scope
