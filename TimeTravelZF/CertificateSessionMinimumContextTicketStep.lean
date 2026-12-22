import TimeTravelZF.CertificateSessionMinimumContextTicketRow

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Admission.Verify.Ticket
open Program Stopping Coding PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row pairMove)
open TreeScan.Travel (pair fst snd)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate (leftField rightField)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open Uniform.Fields.SeedScanner.Safe
open SourceProgram.Checked
open MinimumFold (Search)
variable {n m : Nat} {Δ : List (Formula n)} {w g x y a b r c : Term n}
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000


namespace Prefix
open TreeScan.Travel (cat catNil catCons)
open AnswerCode (head rest)
open TreeScan.Travel.Inputs.Test (termEq)
variable (u : Term 1)
variable {e s : Term n}

def W (e : Term n) := head e
def G (e : Term n) := head (rest e)
def arg (e : Term n) := head (rest (rest e))
def fuel (e : Term n) := head (rest (rest (rest e)))
def suffix (e : Term n) := head (rest (rest (rest (rest e))))
def base (e : Term n) := rest (rest (rest (rest (rest e))))

def symbol (y e : Term n) := (Search.legacy u).guarded.symbol (cat y (suffix e)) (fuel e)
def goal (y e : Term n) := accepts (symbol u y e) (arg e)

def needs (e : Term n) := Formula.conj (envOk (W e) (G e)) (expression (W e) (arg e))
def condition (s e : Term n) :=
  Formula.conj (needs e) (checked (rest s) (W e) (G e) (goal u (head s) e))

def next (x : Term n) (h : Proof Δ (condition u s e)) :
    Row Δ (W e) (G e) (goal u (cons x (head s)) e) := by
  let S := Search.legacy u
  let t := cat (head s) (suffix e)
  let test := Term.binary S.guarded.test x (fuel e)
  have prev : Row Δ (W e) (G e) (accepts (S.guarded.symbol t (fuel e)) (arg e)) :=
    ⟨_,h.conjRight⟩
  have pass := pushRow h.conjLeft.conjLeft h.conjLeft.conjRight
    (Search.safeOk 1 S.test x (fuel e)) (S.valid t (fuel e)) prev
  have eq : Proof Δ (.eq (symbol u (cons x (head s)) e)
      (GateCode.insert test (S.guarded.symbol t (fuel e)))) :=
    (mapTwo S.guarded.machine (catCons x (head s) (suffix e)) (.refl _)).eqTrans
      ((S.guarded.consEq x t (fuel e)).eqTrans
        (Search.selectMap 1 (.refl _) (Search.legacyTake u x (fuel e)) (.refl _)))
  exact pass.cast (move eq.symmEq (.refl _))

def rule := next u (.var 0)
  (show Proof [condition u (.var (n := 3) 1) (.var 2)] (condition u (.var 1) (.var 2)) from
    .logical (.premise .zero))

def initial (e : Term n) := cons .zero (base e)
def update (x s e : Term n) := cons (cons x (head s)) (.ternary (rule u).programOf x s e)
def startCode := TreeScan.Travel.Inputs.Test.term (initial (.var (n := 1) 0))
def stepCode := TreeScan.Travel.Inputs.Test.term (update u (.var (n := 3) 0) (.var 1) (.var 2))
def run (x e : Term n) := Term.binary (Lists.fold startCode (stepCode u)) x e

def nilEq (e : Term n) : Proof Δ (.eq (run u .zero e) (initial e)) := by
  let σ : Fin 1 → Term n := Fin.cases e Fin.elim0
  have h := termEq (Δ := Δ) σ (initial (.var 0))
  simp only [initial,base,rest,cons,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst] at h
  exact (foldNil startCode (stepCode u) e).eqTrans h

def consEq (x y e : Term n) :
    Proof Δ (.eq (run u (cons x y) e) (update u x (run u y e) e)) := by
  let σ : Fin 3 → Term n := Fin.cases x (Fin.cases (run u y e) (Fin.cases e Fin.elim0))
  have h := termEq (Δ := Δ) σ (update u (.var 0) (.var 1) (.var 2))
  simp only [update,head,cons,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst] at h
  exact (foldCons startCode (stepCode u) x y e).eqTrans h

theorem subGoal (σ : Fin n → Term m) (x e : Term n) :
    (goal u x e).subst σ = goal u (x.subst σ) (e.subst σ) := by
  simp only [goal,subAccepts,symbol,Search.symbol,cat,suffix,arg,fuel,head,rest,
    Term.subst_binary,Term.subst_unary]

def advance (x : Term n) (h : Proof Δ (condition u s e)) :
    Proof Δ (checked (.ternary (rule u).programOf x s e) (W e) (G e)
      (goal u (cons x (head s)) e)) := by
  let σ : Fin 3 → Term n := Fin.cases x (Fin.cases s (Fin.cases e Fin.elim0))
  have inp : Proof Δ ((condition u (.var 1) (.var 2)).subst σ) := by
    simp only [condition,needs,envOk,expression,checked,seq,cons,Formula.subst,subGoal,
      W,G,arg,head,rest,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst]
    exact h
  have ans := (rule u).runAt σ inp
  simp only [subGoal,W,G,head,rest,cons,Term.subst_binary,Term.subst_unary,Term.subst] at ans
  exact ans

end Prefix
end TimeTravelZF.Arithmetic.Certificate.Admission.Verify.Ticket
