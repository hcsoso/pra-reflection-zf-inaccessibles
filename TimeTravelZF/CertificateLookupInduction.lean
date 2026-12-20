import TimeTravelZF.CertificateLookupSyntax

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
variable {n : Nat} {Δ : List (Formula n)} {w a b x y p i : Term n}

variable {f : Program 1}
def test (f : Program 1) :=
  let arg : Program 2 := .proj 1
  Sentence.valid.apply₂ (headP.apply₁ ((fold keyCode f).apply₂ (.proj 0) (lhs arg)))
    (succ.apply₁ (rhs arg))

def testEq (f : Program 1) (x p : Term n) :
    Proof Δ (.eq (.binary (test f) x p)
      (.binary Sentence.valid (result f x (head p)) (.unary .succ (rest p)))) := by
  let xs := slots x p
  have i : Proof Δ (.eq (.app (.proj 0) xs) x) := .equation (.proj 0 xs)
  have j : Proof Δ (.eq (.app (.proj 1) xs) p) := .equation (.proj 1 xs)
  exact binaryComp Sentence.valid _ _ xs
    (unaryComp headP _ xs (binaryComp (fold keyCode f) _ _ xs i (unaryComp tailP _ xs j)))
    (unaryComp .succ _ xs (unaryComp headP _ xs j))

def first (f : Program 1) : ListInduction.Base (test f) :=
  fun p => (testEq f .zero p).eqTrans (Translation.moveWell (nilEq _ _) (bottomOk _))

def continueFold (safe : Safe f) : ListInduction.Step (test f) := by
  intro m Γ x y p ih
  have old := (testEq f y p).symmEq.eqTrans ih
  exact (testEq f _ p).eqTrans (Translation.moveWell (consEq _ x y _) (lineOk safe x old))

def allRows (safe : Safe f) (w x p : Term n) :
    Proof Δ (well (.unary .succ w) (result f x p)) := by
  have h := ListInduction.run (test f) (Δ := Δ) (first f) (continueFold safe) x (cons p w)
  have e := (testEq f x _).symmEq.eqTrans h
  have l := pairFields.tailNode (Δ := Δ) p w
  have r := pairFields.headNode (Δ := Δ) p w
  exact (mapTwo Sentence.valid
    (mapOne headP (mapTwo (fold keyCode f) (.refl x) l.symmEq)) (mapOne .succ r.symmEq)).eqTrans e

def answerSafe (safe : Safe f) : Safe (answers f) := by
  intro m Γ w e
  let xs : Fin 1 → Term m := Fin.cases e Fin.elim0
  have es : Proof Γ (.eq (.app entries xs) (.unary entries e)) := .refl _
  have p := binaryComp .add _ _ xs (constantAt 10 xs) (unaryComp Lists.size _ xs es)
  have v := unaryComp headP _ xs (binaryComp (fold keyCode f) _ _ xs es p)
  exact Translation.moveWell v (allRows safe w _ _)

theorem savedAt {j : Nat} (f : Program 1) (h : Correct f) (A : Signed.Formula)
    (ρ : Fin n → Nat) {σ : Pattern.Slots n 29} {τ : Fin 29 → Term j}
    (ok : Pattern.Matches ρ σ τ) :
    (answers f).eval (Fin.cases A.code Fin.elim0) =
      Pattern.eval ρ (Pattern.form (Pattern.extend σ) (saved A (.var 0))) := by
  rw [Pattern.formEval _ _ _ (Pattern.extendMatches ok),answersEq f h j]
  have v := Stored.substCheck (Provenance.row (.zero 1) A) (.var (n := 30) 0) (Pattern.lift τ)
  rw [Provenance.atRow,Provenance.atRow,Formula.subst] at v
  exact congrArg formula (Formula.imp.inj v).2.symm

end TimeTravelZF.Arithmetic.Certificate.AnswerCode