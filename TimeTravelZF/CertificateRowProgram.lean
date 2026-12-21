import TimeTravelZF.CertificateTemplateFrame
import TimeTravelZF.CertificateClaimGenerator

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs (Test.termEq)
variable {m n : Nat} {Δ : List (Formula n)} {C : Formula m} {w g a : Term m}

/-- Compile the certificate written in an arbitrary fixed list of input
variables. Only the code is compiled. Its correctness is obtained by
specializing the checked deduction with the very same inputs. -/
def Row.programOf (r : Row [C] w g a) := TreeScan.Travel.Inputs.Test.term r.code

def Row.runAt (r : Row [C] w g a) (σ : Fin m → Term n) (h : Proof Δ (C.subst σ)) :
    Proof Δ (checked (.app r.programOf σ) (w.subst σ) (g.subst σ) (a.subst σ)) := by
  have k := (PRA.Specialize.closed σ
    (show Proof [] (.imp C (checked r.code w g a)) from .impIntro r.check)).impElim h
  simp only [checked,seq,cons,Formula.subst,Term.subst_binary,Term.subst_unary] at k
  exact (mapOne (course Base.proofStep) (TreeScan.Travel.Inputs.Test.termEq σ r.code)).eqTrans k

end TimeTravelZF.Arithmetic.Certificate.Template