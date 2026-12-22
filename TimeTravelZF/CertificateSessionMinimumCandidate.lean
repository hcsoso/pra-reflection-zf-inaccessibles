import TimeTravelZF.CertificateSessionMinimumFilter

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Candidate
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open AddressCode (ctxCode)
open RootCode (guardTerm)
open Filter (good allowed)
variable {n : Nat} {Δ : List (Formula n)}

def base := constNat 1 1
variable (admit pack : Program 2)

/-- The second argument carries the data fixed before choosing a catalogue. -/
def parameter (x z : Term n) := Term.binary pack x z
def flag (x z : Term n) := Term.binary (allowed base admit) x (parameter pack x z)
def selected (x z : Term n) := guardTerm (flag admit pack x z) x .zero
def actual (x z : Term n) := parameter pack (selected admit pack x z) z

def nil (p : Term n) : Proof Δ (good base admit .zero p) :=
  (foldNil base (Filter.requireAll admit) p).eqTrans (constantAt 1 (Fin.cases p Fin.elim0))

def transfer {x y z : Term n} (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (flag admit pack x z) (flag admit pack y z)) :=
  mapTwo (allowed base admit) e (mapTwo pack e (.refl z))

/-- A failed check replaces the entire candidate by the empty list. The
    parameter is recomputed from the selected list in both branches. -/
def accept (x z : Term n) :
    Proof Δ (good base admit (selected admit pack x z) (actual admit pack x z)) := by
  let A := Formula.eq (flag admit pack x z) .one
  refine TreeScan.Orient.split A ?_ ?_
  · have yes : Proof (A :: Δ) A := .logical (.premise .zero)
    exact (transfer admit pack (z := z) (RootCode.yes x .zero yes)).eqTrans yes
  · have no : Proof (A.neg :: Δ) A.neg := .logical (.premise .zero)
    exact (transfer admit pack (z := z) (RootCode.no x .zero no)).eqTrans
      (nil admit (parameter pack .zero z))

def generate (P : Scheme) (T : (Filter.install base admit P).Templates) (x z : Term n) :
    let p := actual admit pack x z
    Template.HistoryRow P.language Δ (.unary P.width p) (.unary P.context p)
      (P.result (selected admit pack x z) p) :=
  (Filter.install base admit P).generate T (accept admit pack x z)

theorem allValid (Γ : Ctx) (p : Nat)
    (h : ∀ A ∈ Γ, admit.eval (two (formulaCode A) p) = 1) :
    (allowed base admit).eval (two (ctxCode Γ) p) = 1 := by
  unfold ctxCode allowed
  induction Γ with
  | nil => rw [listCode_nil, Lists.fold_nil,base,eval_constNat]
  | cons A Γ ih =>
    have yes := h A (by simp)
    have tail := ih (fun B b => h B (List.mem_cons_of_mem _ b))
    rw [listCode_cons,Lists.fold_cons,Filter.requireAll,eval_ifOne,Filter.test,
      app₂,project,project,first₃,last₃,yes,ite_eq_left rfl,project,second₃]
    exact tail

open Pattern (eval)

theorem unchanged {ρ : Fin n → Nat} {x z : Term n} {Γ : Ctx}
    (hx : eval ρ x = ctxCode Γ)
    (h : ∀ A ∈ Γ, admit.eval (two (formulaCode A) (eval ρ (parameter pack x z))) = 1) :
    eval ρ (selected admit pack x z) = ctxCode Γ ∧
    eval ρ (actual admit pack x z) = eval ρ (parameter pack x z) := by
  have f : eval ρ (flag admit pack x z) = 1 := by
    rw [flag,TupleCode.binaryEval,hx]
    exact allValid admit Γ _ h
  have e : eval ρ (selected admit pack x z) = eval ρ x := RootCode.guarded ρ _ _ f
  exact ⟨e.trans hx,by rw [actual,parameter,TupleCode.binaryEval,e,parameter,TupleCode.binaryEval]⟩

open TreeScan.Travel.Inputs
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable (P : Scheme) (R : Program 2)

def observed (x p : Term n) := Scan.read (rules P.language).scanner (.binary R x p)
def expected (x p : Term n) := seq (.unary P.width p) (.unary P.context p) (P.witness x p)
def check := equalP (Test.term (observed P R (.var (n := 2) 0) (.var 1)))
  (Test.term (expected P (.var (n := 2) 0) (.var 1)))

def restart (x p : Term n) (yes : Proof Δ (.eq (.binary (check P R) x p) .one)) :
    Template.HistoryRow P.language Δ (.unary P.width p) (.unary P.context p) (P.witness x p) := by
  have h := (Test.equality (slots x p) (observed P R (.var (n := 2) 0) (.var 1))
    (expected P (.var (n := 2) 0) (.var 1))).take yes
  simp only [observed,expected,Scan.read,seq,cons,Scheme.witness,Term.subst_binary,Term.subst_unary,
    Term.subst] at h
  exact ⟨.binary R x p,h⟩

theorem checkIff (a p : Nat) :
    (check P R).eval (two a p) = 1 ↔
      eval (two a p) (observed P R (.var (n := 2) 0) (.var 1)) =
      eval (two a p) (expected P (.var (n := 2) 0) (.var 1)) := by
  rw [check,eval_equalP]
  rfl

open AnswerCode (head rest)
open Template (HistoryRow)

def install := Filter.install base (check P R) P

def templates
    (start : HistoryRow P.language [(install P R).accepts .zero (.var (n := 2) 1)]
      (.unary P.width (.var 1)) (.unary P.context (.var 1)) (P.result .zero (.var 1)))
    (step : HistoryRow P.language
      [(install P R).accepts (cons (head (.var (n := 2) 0)) (rest (.var 0))) (.var 1)]
      (.unary P.width (.var 1)) (.unary P.context (.var 1))
      (P.rule (head (.var 0)) (rest (.var 0)) (.var 1))) :
    (install P R).Templates where
  admit := check P R
  split := Filter.splitLaw base (check P R) P _ _ _
  start := start
  restart := restart P R _ _ (.logical (.premise .zero))
  select := step

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Candidate
