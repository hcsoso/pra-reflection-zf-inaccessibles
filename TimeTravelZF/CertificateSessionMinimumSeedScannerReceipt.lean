import TimeTravelZF.CertificateSessionMinimumSeedScannerEvaluate
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Coding Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 300000

open Template (Row pairMove)
open CompileTerm.Checked (evaluate valid)
open RootCut (frame data four)
variable {g x y : Term 2}

def fieldsOk (h : Proof hypotheses (expression width x)) :
    ∀ i, Proof hypotheses (expression width (four (cons .zero .zero) RootCut.target DenialCode.code x i)) := by
  have lt : Proof hypotheses (lower width .one) :=
    withinOf ((succAdd .zero (.var 0)).eqTrans (mapOne .succ (zeroAdd _)))
  exact Fin.cases (variableOk lt) (Fin.cases targetOk (Fin.cases denialOk (Fin.cases h (fun i => Fin.elim0 i))))

def dataOk (k : Nat) (h : Proof hypotheses (expression width x)) :
    Proof hypotheses (expression width (data k DenialCode.code x)) :=
  Pattern.exprProof _ (fieldsOk h) (RootCut.frame k (.var 0) (.var 1) (.var 2) (.var 3))

def frameLaw (k : Nat) :
    Proof (n := 5) [] (.imp (.eq (.var 3) (.var 4)) (.eq
      (RootCut.frame k (.var 0) (.var 1) (.var 2) (.var 3))
      (RootCut.frame k (.var 0) (.var 1) (.var 2) (.var 4)))) := by
  let A := Formula.eq (RootCut.frame k (.var (n := 6) 1) (.var 2) (.var 3) (.var 4))
    (RootCut.frame k (.var 1) (.var 2) (.var 3) (.var 0))
  have e : Proof [Formula.eq (.var (n := 5) 3) (.var 4)] (A.instantiate (.var 4)) := by
    refine .replace A (x := .var 3) (.logical (.premise .zero)) ?_
    simp only [A,Formula.instantiate,Formula.subst,RootCut.frameSub,Term.subst]
    exact .refl _
  simp only [A,Formula.instantiate,Formula.subst,RootCut.frameSub,Term.subst] at e
  exact .impIntro e

def schema (k : Nat) : Term 4 := RootCut.frame k (.var 0) (.var 1) (.var 2) (.var 3)
def inject (i : Fin 5) : Fin 4 → Term 5 := four (.var 0) (.var 1) (.var 2) (.var i)

def law (k : Nat) :
    Proof (n := 5) [] (.imp (.eq (.var 3) (.var 4))
      (.eq ((schema k).subst (inject 3)) ((schema k).subst (inject 4)))) := by
  rw [schema,RootCut.frameSub,RootCut.frameSub]
  exact frameLaw k

theorem plugged {j : Nat} (σ : Fin m → Term n) (τ : Fin j → Term m) (t : Term j) :
    Pattern.expr σ (t.subst τ) = Pattern.expr (fun i => Pattern.expr σ (τ i)) t := by
  induction t with
  | var => rfl
  | app f xs ih => simp only [Term.subst,Pattern.expr,ih]

def replaceData (k : Nat) (ctx : Proof hypotheses (envOk width g))
    (hx : Proof hypotheses (expression width x)) (hy : Proof hypotheses (expression width y))
    (h : Row hypotheses width g (equals x y)) :
    Row hypotheses width g (equals (data k DenialCode.code x) (data k DenialCode.code y)) := by
  let xs : Fin 5 → Term 2 := Fin.cases (cons .zero .zero) (four RootCut.target DenialCode.code x y)
  have ok : ∀ i, Proof hypotheses (expression width (xs i)) := by
    intro j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))))) j
    · exact fieldsOk hx 0
    · exact targetOk
    · exact denialOk
    · exact hx
    · exact hy
  have r := Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv ctx) (law k)
  simp only [Pattern.form,direct,plugged] at r
  have e (i : Fin 5) : (fun j => Pattern.expr xs (inject i j)) =
      four (cons .zero .zero) RootCut.target DenialCode.code (xs i) := by
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))) j <;> rfl
  rw [e,e] at r
  exact ⟨_,applyRow ctx (equalsOk (dataOk k hx) (dataOk k hy)) r.check h.check⟩

def receipt (k : Nat) (u : Term 2) (ctx : Proof hypotheses (envOk width g)) :
    Row hypotheses width g (equals (RootCode.root width (guardedRoot k u) 0)
      (data k DenialCode.code (safe width (script k u)))) := by
  have s := safeOk (Δ := hypotheses) width (script k u)
  have h := dataOk k (RootCode.applyOk (valid s) 0)
  have e := Root.chain ctx (RootCode.applyOk (valid h) 0) h (dataOk k s) (evaluate ctx h)
    (replaceData k ctx (RootCode.applyOk (valid s) 0) s (evaluate ctx s))
  exact e.cast (pairMove 1 (inputEq k u 0).symmEq (.refl _))
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
