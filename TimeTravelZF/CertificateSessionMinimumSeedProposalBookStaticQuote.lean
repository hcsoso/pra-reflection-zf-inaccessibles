import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentBooks
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterGuard
import TimeTravelZF.CertificateGround
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent
open Program PRLogic PRA Scan Assembly Stopping
open Aux Aux.Replay Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan
open Inaccessible.Induction.Transfer
open Library (Site Reach)
open Library.Encode (val code)
variable {n : Nat} {Δ : List (Formula n)} {P : Program 2}
set_option maxRecDepth 7500
set_option maxHeartbeats 650000
set_option pp.maxSteps 140
attribute [local irreducible] Arithmetic.Certificate.program
namespace Static

/-- The closed grammar checker and the quotation decoder run at numerals.
Only their general evaluation theorems are needed here. -/
def syntaxAt (B : Book) : Proof Δ (TreeSyntax.ok (addr B)) := by
  have h := ground (Δ := Δ) TreeSyntax.parser (program (Source.Quote.addr B.closed.proof [B.bad])) 0
  rw [TreeSyntax.accepts (TreeSyntax.tree B.closed.proof [B.bad])] at h
  exact h

def quoted {p : Program 2} (ok : Quotation.correct p) :
    Proof Δ (.eq (Evaluation.raw (.numeral (program p))) (val p)) := by
  have h := ground (Δ := Δ) (Indexed.scan Quotation.step) (program p) 0
  change Proof Δ (.eq (Evaluation.raw (.numeral (program p))) (.numeral (Quotation.read (program p)))) at h
  rw [ok (two 0 0)] at h
  exact h.eqTrans (ground p 0 0).symmEq

def lowerAt (B : Book) :
    Proof Δ (.eq (Evaluation.lower (addr B)) (lowered (ClosedUse.raw B.closed))) :=
  mapOne lowerCode (quoted (Quotation.tree _ _))

def context (A : F) :
    Proof Δ (.eq (Opening.C (cons (.numeral (formulaCode A)) .zero))
      (val (Source.Quote.contextP [A]))) := by
  have e := ground (Δ := Δ) AddressCode.packCtx (AddressCode.ctxCode [A]) 0
  rw [AddressCode.packEq] at e
  have eq := nodeNumeral (Δ := Δ) (formulaCode A) 0
  have ready : Proof Δ (.eq (AddressCode.pack (cons (.numeral (formulaCode A)) .zero))
      (.numeral (program (Source.Quote.contextP [A])))) :=
    (mapTwo AddressCode.packCtx eq.symmEq (.refl _)).eqTrans e
  exact (ContextRead.move ready).eqTrans (quoted (Quotation.context _))

end Static
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent
