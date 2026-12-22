import TimeTravelZF.CertificateSessionMinimumSeedDepthRules
import TimeTravelZF.CertificateRowProgram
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

open TreeScan.Travel.Inputs
open TreeScan.Travel (pair)
open Canonical (args)

structure Check where
  formula : Formula 4
  plain : QuantifierFree formula

def four (m d x p : Term n) : Fin 4 → Term n := Fin.cases m (Fin.cases d (slots x p))
def six (m d x y p q : Term n) : Fin 6 → Term n := Fin.cases m (Fin.cases d (four x y p q))

theorem runSub {j : Nat} (σ : Fin n → Term j) (s : Program 2) (m d x : Term n) :
    (run s m d x).subst σ = run s (m.subst σ) (d.subst σ) (x.subst σ) := by
  simp only [run,WidthScan.key,WidthScan.reserve,pair,TreeScan.Travel.plus,Term.subst_binary]

namespace Check
variable (c : Check) {p q : Term n}

def accepts (m d x p : Term n) := c.formula.subst (four m d x p)

theorem sub {j : Nat} (σ : Fin n → Term j) (m d x p : Term n) :
    (c.accepts m d x p).subst σ = c.accepts (m.subst σ) (d.subst σ) (x.subst σ) (p.subst σ) := by
  unfold accepts
  rw [PRA.Specialize.formulaComp]
  apply congrArg (fun u => c.formula.subst u)
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l => Fin.elim0 l)))) i

def transport (e : Proof Δ (.eq p q)) (h : Proof Δ (c.accepts m d x q)) :
    Proof Δ (c.accepts m d x p) := by
  have r := (Test.correct (four m d x q) c.plain).give h
  apply (Test.correct (four m d x p) c.plain).take
  refine Proof.eqTrans (Proof.replaceArgs (ys := four m d x q) (.refl _) ?_) r
  exact Fin.cases (.refl _) (Fin.cases (.refl _) (Fin.cases (.refl _) (Fin.cases e (fun l => Fin.elim0 l))))

def request (s : Program 2) : Term 3 :=
  .app (Test.code c.formula) (four (.var 0) (.var 1) (.var 2) (run s (.var 0) (.var 1) (.var 2)))

def test (s : Program 2) := Test.term (c.request s)

def testEq (s : Program 2) (m d x : Term n) :
    Proof Δ (.eq (.ternary (c.test s) m d x)
      (.app (Test.code c.formula) (four m d x (run s m d x)))) := by
  have h := Test.termEq (Δ := Δ) (Canonical.args m d x) (c.request s)
  refine Proof.replaceArgs h ?_
  intro i
  have v := runSub (Canonical.args m d x) s (.var 0) (.var 1) (.var 2)
  exact Fin.cases (.refl _) (Fin.cases (.refl _) (Fin.cases (.refl _) (Fin.cases
    (show Proof Δ (.eq ((run s (.var 0) (.var 1) (.var 2)).subst (Canonical.args m d x)) (run s m d x)) from
      by rw [v]; exact .refl _) (fun l => Fin.elim0 l)))) i

def input (s : Program 2) (m d x : Term n) := Formula.eq (.ternary (c.test s) m d x) .one

def decode (h : Proof Δ (c.input s m d x)) : Proof Δ (c.accepts m d x (run s m d x)) :=
  (Test.correct _ c.plain).take ((c.testEq s m d x).symmEq.eqTrans h)

def encode (e : Proof Δ (.eq (run s m d x) p)) (h : Proof Δ (c.accepts m d x p)) :
    Proof Δ (c.input s m d x) :=
  (c.testEq s m d x).eqTrans ((Test.correct _ c.plain).give (c.transport e h))

end Check

end TimeTravelZF.Arithmetic.Certificate.SeedDescent.DepthFold
