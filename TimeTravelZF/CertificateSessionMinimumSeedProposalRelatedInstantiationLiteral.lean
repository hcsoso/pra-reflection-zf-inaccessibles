import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationComplete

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

def varAt (j : Nat) : Proof Δ (.eq (val (Source.Quote.num (.var j))) (tagTerm 0 (.numeral j))) :=
  Library.Encode.tag 0 (numeralEquation Library.Encode.args j)

def Key (Δ : List (Formula n)) (op : Program 3) (d b : Term n) (σ : Nat → Num) :=
  ∀ j : Nat, Proof Δ (.eq (.ternary op (.numeral j) d b) (val (Source.Quote.num (σ j))))

def term (op : Program 3) (d b : Term n) (σ : Nat → Num)
    (key : Key Δ op d b σ) (t : Num) :
    Proof Δ (.eq (Numerals.act op (val (Source.Quote.num t)) d b) (val (Source.Quote.num (subTerm σ t)))) := by
  match t with
  | .var j =>
    exact (mapThree (Ternary.scan (Numerals.step op)) (varAt j) (.refl _) (.refl _)).eqTrans
      ((Numerals.variableAt op _ _ _).eqTrans (key j))
  | .zero =>
    have e := Library.Encode.tag (Δ := Δ) 1 (Library.Encode.ident (lit 0))
    exact (mapThree (Ternary.scan (Numerals.step op)) e (.refl _) (.refl _)).eqTrans ((Numerals.constant op _ _ _).eqTrans e.symmEq)
  | .succ u =>
    have e := Library.Encode.tag (Δ := Δ) 2 (Library.Encode.ident (Source.Quote.num u))
    have r := Library.Encode.tag (Δ := Δ) 2 (Library.Encode.ident (Source.Quote.num (subTerm σ u)))
    exact (mapThree (Ternary.scan (Numerals.step op)) e (.refl _) (.refl _)).eqTrans ((Numerals.branch2 op _ _ _).eqTrans
      ((mapTwo .nodeCode (.refl _) (term op d b σ key u)).eqTrans r.symmEq))
  | .add u v =>
    have e := Library.Encode.tag (Δ := Δ) 3 (Library.Encode.join (Library.Encode.ident (Source.Quote.num u)) (Library.Encode.ident (Source.Quote.num v)))
    have r := Library.Encode.tag (Δ := Δ) 3
      (Library.Encode.join (Library.Encode.ident (Source.Quote.num (subTerm σ u))) (Library.Encode.ident (Source.Quote.num (subTerm σ v))))
    exact (mapThree (Ternary.scan (Numerals.step op)) e (.refl _) (.refl _)).eqTrans ((Numerals.branch3 op _ _ _ _).eqTrans
      ((mapTwo .nodeCode (.refl _) (mapTwo .pairCode (term op d b σ key u)
        (term op d b σ key v))).eqTrans r.symmEq))
  | .mul u v =>
    have e := Library.Encode.tag (Δ := Δ) 4 (Library.Encode.join (Library.Encode.ident (Source.Quote.num u)) (Library.Encode.ident (Source.Quote.num v)))
    have r := Library.Encode.tag (Δ := Δ) 4
      (Library.Encode.join (Library.Encode.ident (Source.Quote.num (subTerm σ u))) (Library.Encode.ident (Source.Quote.num (subTerm σ v))))
    exact (mapThree (Ternary.scan (Numerals.step op)) e (.refl _) (.refl _)).eqTrans ((Numerals.branch4 op _ _ _ _).eqTrans
      ((mapTwo .nodeCode (.refl _) (mapTwo .pairCode (term op d b σ key u)
        (term op d b σ key v))).eqTrans r.symmEq))
termination_by structural t

def offset (d j : Nat) : Num := .var (d+j)
def raise (d : Nat) (b : Num) :
    Proof Δ (.eq (Numerals.raised (val (Source.Quote.num b)) (.numeral d))
      (val (Source.Quote.num (subTerm (offset d) b)))) := by
  refine term Numerals.raiseIndex (.numeral d) .zero (offset d) ?_ b
  intro j
  let ρ := Scan.inputs (Term.numeral (n := n) j) (.numeral d) .zero
  exact (binaryComp .nodeCode _ _ ρ (constantAt 0 _)
    ((binaryComp .add _ _ ρ (.equation (.proj 1 _)) (.equation (.proj 0 _))).eqTrans
      (numeralSum d j))).eqTrans (varAt _).symmEq

def plug (d : Nat) (b : Num) (j : Nat) : Num :=
  if j < d then .var j else if j = d then subTerm (offset d) b else .var (j-1)

def replaceKey (d : Nat) (b : Num) :
    Key Δ Numerals.replace (.numeral d) (val (Source.Quote.num b)) (plug d b) := by
  intro j
  by_cases small : j < d
  · rw [plug,ite_eq_left small]
    exact (Numerals.near _ (toUpper (Raise.numeralLe (j+1) d small))).eqTrans (varAt _).symmEq
  rw [plug,ite_eq_right small]
  by_cases same : j = d
  · subst j
    rw [ite_eq_left rfl]
    exact (Numerals.same _ _).eqTrans (raise _ _)
  rw [ite_eq_right same]
  cases j with
  | zero => exact False.elim (by omega)
  | succ j =>
    exact (Numerals.far _ (toUpper (Raise.numeralLe (d+1) (j+1) (by omega)))).eqTrans
      ((mapTwo .nodeCode (.refl _) (predSucc _)).eqTrans (varAt j).symmEq)

def atTerm (d : Nat) (b t : Num) :
    Proof Δ (.eq (substNum Numerals.op (val (Source.Quote.num b)) (val (Source.Quote.num t)) (.numeral d))
      (val (Source.Quote.num (subTerm (plug d b) t)))) :=
  term _ _ _ _ (replaceKey d b) t

end LiteralSubst


end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
