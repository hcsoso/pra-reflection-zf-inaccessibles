import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationLiteral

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

theorem offsetUp (d : Nat) (b : Num) :
    subTerm nextVar (subTerm (offset d) b) = subTerm (offset (d+1)) b := by
  induction b <;> simp only [subTerm,offset,nextVar, *]
  · simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem plugUp (d : Nat) (b : Num) : Aux.under (plug d b) = plug (d+1) b := by
  funext j
  cases j with
  | zero => simp [Aux.under,ZF.push,plug]
  | succ j =>
    change subTerm nextVar (plug d b j) = plug (d+1) b (j+1)
    simp only [plug,Nat.succ_lt_succ_iff,Nat.succ.injEq]
    split
    · rfl
    split
    · exact offsetUp d b
    simp only [subTerm,nextVar]
    congr 1
    omega

theorem plugZero (b : Num) : plug 0 b = ZF.push b Signed.Term.var := by
  have base : subTerm (offset 0) b = b := by
    have h : offset 0 = Signed.Term.var := by funext j; simp [offset]
    rw [h]
    exact AuxCode.unchanged _
  funext j
  cases j <;> simp [plug,ZF.push,base]

def atFormula (b : Num) (A : F) (d : Nat) :
    Proof Δ (.eq (concrete.form (val (Source.Quote.form A)) (.numeral d) (val (Source.Quote.num b)))
      (val (Source.Quote.form (A.substN (plug d b))))) := by
  match A with
  | .eq i l =>
    have e := Library.Encode.tag (Δ := Δ) 0 (Library.Encode.ident (mk (lit i) (lit l)))
    exact Instantiation.low Numerals.op _ _ 0 (by decide)
      ((mapOne .leftCode (mapOne .pred e)).eqTrans (headEq _ _))
  | .mem i l =>
    have e := Library.Encode.tag (Δ := Δ) 1 (Library.Encode.ident (mk (lit i) (lit l)))
    exact Instantiation.low Numerals.op _ _ 1 (by decide)
      ((mapOne .leftCode (mapOne .pred e)).eqTrans (headEq _ _))
  | .prec i l =>
    have e := Library.Encode.tag (Δ := Δ) 2 (Library.Encode.ident (mk (lit i) (lit l)))
    exact Instantiation.low Numerals.op _ _ 2 (by decide)
      ((mapOne .leftCode (mapOne .pred e)).eqTrans (headEq _ _))
  | .roof i =>
    have e := Library.Encode.tag (Δ := Δ) 3 (Library.Encode.ident (lit i))
    exact Instantiation.low Numerals.op _ _ 3 (by decide)
      ((mapOne .leftCode (mapOne .pred e)).eqTrans (headEq _ _))
  | .bank i =>
    have e := Library.Encode.tag (Δ := Δ) 4 (Library.Encode.ident (lit i))
    exact Instantiation.low Numerals.op _ _ 4 (by decide)
      ((mapOne .leftCode (mapOne .pred e)).eqTrans (headEq _ _))
  | .row u i =>
    have e := Library.Encode.tag (Δ := Δ) 5 (Library.Encode.join (Library.Encode.ident (Source.Quote.num u)) (Library.Encode.ident (lit i)))
    have r := Library.Encode.tag (Δ := Δ) 5 (Library.Encode.join (Library.Encode.ident (Source.Quote.num (subTerm (plug d b) u))) (Library.Encode.ident (lit i)))
    exact (Instantiation.move Numerals.op _ _ e).eqTrans ((Instantiation.lift5 Numerals.op _ _ _ _).eqTrans
      ((mapTwo .nodeCode (.refl _) (mapTwo .pairCode (atTerm d b u)
        (.refl _))).eqTrans r.symmEq))
  | .numEq u v =>
    have e := Library.Encode.tag (Δ := Δ) 6 (Library.Encode.join (Library.Encode.ident (Source.Quote.num u)) (Library.Encode.ident (Source.Quote.num v)))
    have r := Library.Encode.tag (Δ := Δ) 6 (Library.Encode.join (Library.Encode.ident (Source.Quote.num (subTerm (plug d b) u))) (Library.Encode.ident (Source.Quote.num (subTerm (plug d b) v))))
    exact (Instantiation.move Numerals.op _ _ e).eqTrans ((Instantiation.lift6 Numerals.op _ _ _ _).eqTrans
      ((mapTwo .nodeCode (.refl _) (mapTwo .pairCode (atTerm d b u)
        (atTerm d b v))).eqTrans r.symmEq))
  | .lt u v =>
    have e := Library.Encode.tag (Δ := Δ) 7 (Library.Encode.join (Library.Encode.ident (Source.Quote.num u)) (Library.Encode.ident (Source.Quote.num v)))
    have r := Library.Encode.tag (Δ := Δ) 7 (Library.Encode.join (Library.Encode.ident (Source.Quote.num (subTerm (plug d b) u))) (Library.Encode.ident (Source.Quote.num (subTerm (plug d b) v))))
    exact (Instantiation.move Numerals.op _ _ e).eqTrans ((Instantiation.lift7 Numerals.op _ _ _ _).eqTrans
      ((mapTwo .nodeCode (.refl _) (mapTwo .pairCode (atTerm d b u)
        (atTerm d b v))).eqTrans r.symmEq))
  | .neg U =>
    have e := Library.Encode.tag (Δ := Δ) 8 (Library.Encode.ident (Source.Quote.form U))
    have r := Library.Encode.tag (Δ := Δ) 8 (Library.Encode.ident (Source.Quote.form (U.substN (plug d b))))
    exact (Instantiation.move Numerals.op _ _ e).eqTrans ((Instantiation.lift8 Numerals.op _ _ _).eqTrans
      ((mapTwo .nodeCode (.refl _) (atFormula b U d)).eqTrans r.symmEq))
  | .conj U V =>
    have e := Library.Encode.tag (Δ := Δ) 9 (Library.Encode.join (Library.Encode.ident (Source.Quote.form U)) (Library.Encode.ident (Source.Quote.form V)))
    have r := Library.Encode.tag (Δ := Δ) 9 (Library.Encode.join (Library.Encode.ident (Source.Quote.form (U.substN (plug d b)))) (Library.Encode.ident (Source.Quote.form (V.substN (plug d b)))))
    exact (Instantiation.move Numerals.op _ _ e).eqTrans ((Instantiation.lift9 Numerals.op _ _ _ _).eqTrans
      ((mapTwo .nodeCode (.refl _) (mapTwo .pairCode (atFormula b U d)
        (atFormula b V d))).eqTrans r.symmEq))
  | .ex U =>
    have e := Library.Encode.tag (Δ := Δ) 10 (Library.Encode.ident (Source.Quote.form U))
    have r := Library.Encode.tag (Δ := Δ) 10 (Library.Encode.ident (Source.Quote.form (U.substN (plug d b))))
    exact (Instantiation.move Numerals.op _ _ e).eqTrans ((Instantiation.lift10 Numerals.op _ _ _).eqTrans
      ((mapTwo .nodeCode (.refl _) (atFormula b U d)).eqTrans r.symmEq))
  | .exN U =>
    rw [F.substN,plugUp]
    have e := Library.Encode.tag (Δ := Δ) 11 (Library.Encode.ident (Source.Quote.form U))
    have r := Library.Encode.tag (Δ := Δ) 11 (Library.Encode.ident (Source.Quote.form (U.substN (plug (d+1) b))))
    exact (Instantiation.move Numerals.op _ _ e).eqTrans ((Instantiation.lift11 Numerals.op _ _ _).eqTrans
      ((mapTwo .nodeCode (.refl _) (atFormula b U (d+1))).eqTrans r.symmEq))
termination_by structural A
end LiteralSubst

def applyAt (A : F) (b : Num) :
    Proof Δ (.eq (concrete.form (val (Source.Quote.form A)) .zero (val (Source.Quote.num b))) (val (Source.Quote.form (A.instN b)))) := by
  have e := LiteralSubst.atFormula (Δ := Δ) b A 0
  rw [LiteralSubst.plugZero] at e
  exact e

def applyTerm (t b : Num) :
    Proof Δ (.eq (substNum Numerals.op (val (Source.Quote.num b)) (val (Source.Quote.num t)) .zero)
      (val (Source.Quote.num (Aux.subTerm (ZF.push b Signed.Term.var) t)))) := by
  have e := LiteralSubst.atTerm (Δ := Δ) 0 b t
  rw [LiteralSubst.plugZero] at e
  exact e


end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
