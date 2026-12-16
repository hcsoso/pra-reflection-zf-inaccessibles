import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumCaller

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace Minimum
open Library.Partial

def numeralStep : Program 1 := Lowering.fixed 2 (.proj 0)
def literal (i : Term n) := Term.binary (Internal.walk numeralStep) i (tagTerm 1 .zero)

def literalSucc (i : Term n) :
    Proof Δ (.eq (literal (.unary .succ i)) (tagTerm 2 (literal i))) := by
  let ys : Fin 1 → Term n := Fin.cases (literal i) Fin.elim0
  exact (walkSucc numeralStep i (tagTerm 1 .zero)).eqTrans
    (fixedEq 2 (.equation (.proj 0 ys)))

def closeBase (u : Term n) :
    Proof Δ (.eq (.binary Partial.closeCode (literal .zero) u) (tagTerm 0 .zero)) := by
  let ys : Fin 2 → Term n := Fin.cases .zero (Fin.cases u Fin.elim0)
  exact (mapTwo Partial.closeCode (walkZero numeralStep (tagTerm 1 .zero)) (.refl u)).eqTrans
    ((highEq protectSlot zeroSlot _ _).eqTrans (fixedEq 0 (.equation (.zero ys))))

def closeNext (h : Proof Δ (.eq (.binary Partial.closeCode (literal i) u) (tagTerm 0 i))) :
    Proof Δ (.eq (.binary Partial.closeCode (literal (.unary .succ i)) u) (tagTerm 0 (.unary .succ i))) :=
  (mapTwo Partial.closeCode (literalSucc i) (.refl u)).eqTrans
    (Partial.succEq protectSlot zeroSlot (t := .lit i) h)

/-- The number of successor nodes is an object-language variable. -/
def closeLiteral (i u : Term n) :
    Proof Δ (.eq (.binary Partial.closeCode (literal i) u) (tagTerm 0 i)) := by
  let a : Term (n+1) := .binary Partial.closeCode (literal (.var 0)) (rise u)
  let b : Term (n+1) := tagTerm 0 (.var 0)
  have law : Proof Δ ((Formula.eq a b).instantiate i) := by
    refine eqInd a b i ?_ ?_
    · simp only [a,b,literal,tagTerm,Term.numeral,Formula.instantiate,Formula.subst,
        Term.subst_binary,Term.subst_unary,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact closeBase u
    · simp only [a,b,literal,tagTerm,Term.numeral,atSuccessor,Formula.subst,
        Term.subst_binary,Term.subst_unary,Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact closeNext (i := .var 0) (u := rise u) assumeEq
  simpa only [a,b,literal,tagTerm,Term.numeral,Formula.instantiate,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using law

def boundSlot (w i : Term n) :
    Proof Δ (.eq (termLabel 1 (frame w i) (.var 1)) (tagTerm 0 i)) :=
  (closeEq 1 (Env.nums (frame w i)) (.var 1)).eqTrans
    (mapTwo .nodeCode (.refl _) (Library.Eval.readHead w i))

def trial (A : F) (i : Term n) :=
  tagTerm 11 (joinCode 9 (joinCode 7 (val (num (.var 0))) (literal i))
    (val (form (A.substN (Aux.under nextVar)))))

def fixedTrial (A : F) (w i j : Term n) :
    Proof Δ (.eq (Partial.Walk.code (frame w j) (trial A i))
      (label (frame w i) 0 (.exN (lowerBody A)))) := by
  let y := frame w j
  let f := trial A i
  have room := Rename.initial (Δ := Δ) f (Env.nums y)
  have body := room.bind (bodySmaller (.numeral 11)
    (joinCode 9 (joinCode 7 (val (num (.var 0))) (literal i))
    (val (form (A.substN (Aux.under nextVar))))))
  have atOne := (Partial.Walk.beginAt f (Env.nums y)).more room (bodySmaller _ _)
  refine (Partial.Walk.start true _ _).eqTrans ?_
  refine (Partial.Walk.at11 true _ _ _ room).eqTrans (mapTwo .nodeCode (.refl _) ?_)
  refine (Partial.Walk.at9 true _ _ _ _ body).eqTrans (mapTwo .nodeCode (.refl _) ?_)
  refine mapTwo .pairCode ((Partial.Walk.terms true 7 (by decide) _ _ _ _).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode ?_ ?_))) ?_
  · exact (atOne.closeTerm (.var 0)).eqTrans ((closeEq 1 _ (.var 0)).eqTrans
      (closeEq 1 (Env.nums (frame w i)) (.var 0)).symmEq)
  · exact (atOne.apply true _).eqTrans ((closeLiteral i _).eqTrans (boundSlot w i).symmEq)
  · have same := (Partial.numberLift (Δ := Δ) w j (.exN A)).eqTrans
      (Partial.numberLift w i (.exN A)).symmEq
    exact (Partial.Walk.closeFormula (A.substN (Aux.under nextVar)) atOne
      (body.below (rightSmaller _ _ _))).eqTrans (Partial.Walk.strip 11 same)

def trialAgreement (A : F) (w i j : Term n) :
    Proof Δ (Cert.Vault.Correspondence.agreement (frame w i) (frame w j)
      (question A) (trial A i)) := by
  have eq := Encode.tag 11 (Encode.ident (Δ := Δ) (form (lowerBody A)))
  exact (mapTwo (Partial.Walk.run true) eq.symmEq (.refl _)).eqTrans
    ((Partial.Walk.codeEq (frame w i) (.exN (lowerBody A))).eqTrans (fixedTrial A w i j).symmEq)
end Minimum

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
