import TimeTravelZF.CertificateSessionMinimumSeedProposalBookStaticQuote
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationQuoted

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)}
namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}
namespace ProofTree.Path.Retain.Related.Instantiation
open Inputs Inputs.Archive Inputs.Archive.Links ObjectWalk
open Arithmetic.Certificate
open Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Assembly
open Cert (header pointer)
open Cert.Vault.Correspondence (agreement)
set_option maxRecDepth 6500
set_option maxHeartbeats 650000


open Inaccessible.Induction Aux Aux.Replay
open Indexed (W fetch)
open Substitution (lift)
open Target (raw l r)
open RenameCode (branch wrap)
variable {P : Program 3}

open Library.Encode (val ident tag join)
open Source.Quote (form num lit mk)
namespace LiteralSubst
open Aux

def canonicalTerm (b : Num) : Proof Δ (NumberLift.term (val (Source.Quote.num b))) := by
  have e := ground (Δ := Δ) SourceProgram.termP b.code 0
  rw [AddressCode.termValue] at e
  have v := ground (Δ := Δ) (Source.Quote.num b) 0 0
  rw [Source.Quote.eval_num] at v
  exact (NumberLift.numMap v).eqTrans ((ContextRead.move e).eqTrans
    (Descent.Static.quoted (Quotation.number b)))

def canonicalFormula (A : F) : Proof Δ (NumberLift.fixed (val (Source.Quote.form A))) := by
  have e := ground (Δ := Δ) AddressCode.formulaP (formulaCode A) 0
  have eq : AddressCode.formulaP.eval (Stopping.two (formulaCode A) 0) =
      program (Source.Quote.form A) := AddressCode.formEq A
  rw [eq] at e
  have v := ground (Δ := Δ) (Source.Quote.form A) 0 0
  rw [Source.Quote.eval_form] at v
  let σ : Fin 1 → Term n := Fin.cases (Term.numeral (formulaCode A)) Fin.elim0
  have q : Proof Δ (.eq (AddressCode.quoted (.numeral (formulaCode A)))
      (.numeral (program (Source.Quote.form A)))) :=
    (binaryComp AddressCode.formulaP _ _ σ (.equation (.proj 0 _)) (.equation (.zero _))).eqTrans e
  exact (Opening.Rmap v).eqTrans ((ContextRead.move q).eqTrans (Descent.Static.quoted (Quotation.formula A)))
end LiteralSubst

def validAt (A : F) (b : Num) :
    Proof Δ (ready (val (Source.Quote.form A)) (val (Source.Quote.num b))) :=
  .conjIntro (LiteralSubst.canonicalFormula _) (LiteralSubst.canonicalTerm _)


end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
