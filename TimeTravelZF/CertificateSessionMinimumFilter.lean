import TimeTravelZF.CertificateSessionMinimumFoldSchema
import TimeTravelZF.CertificateCatalogueGate

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open AnswerCode (head rest)
open TreeScan.Orient (selectYes selectNo split)
variable {n : Nat} {Δ : List (Formula n)} {x y p : Term n}

namespace Filter

def test (admit : Program 2) : Program 3 := admit.apply₂ (.proj 0) (.proj 2)
def keep (admit : Program 2) :=
  Program.ifOne (test admit) (nodeCode.apply₂ (.proj 0) (.proj 1)) (.proj 1)
def requireAll (admit : Program 2) := Program.ifOne (test admit) (.proj 1) (.zero 3)
def sieve (admit : Program 2) := Lists.fold (.zero 1) (keep admit)
def allowed (base : Program 1) (admit : Program 2) := Lists.fold base (requireAll admit)

def filtered (admit : Program 2) (x p : Term n) := Term.binary (sieve admit) x p
def good (base : Program 1) (admit : Program 2) (x p : Term n) :=
  Formula.eq (.binary (allowed base admit) x p) .one

variable (base : Program 1) (admit : Program 2)

def probe (x y p : Term n) :
    Proof Δ (.eq (.ternary (test admit) x y p) (.binary admit x p)) := by
  let σ := Scheme.triple x y p
  exact binaryComp admit _ _ σ (.equation (.proj 0 σ)) (.equation (.proj 2 σ))

def skipTest (y : Term n) (no : Proof Δ (Formula.eq (.binary admit x p) .one).neg) :
    Proof Δ (Formula.eq (.ternary (test admit) x y p) .one).neg :=
  .impIntro (.impElim (PRA.under _ no)
    ((probe (Δ := _ :: Δ) admit x y p).symmEq.eqTrans (.logical (.premise .zero))))

def allHit (y : Term n) (yes : Proof Δ (.eq (.binary admit x p) .one)) :
    Proof Δ (.eq (.binary (allowed base admit) (cons x y) p) (.binary (allowed base admit) y p)) := by
  let t := Term.binary (allowed base admit) y p
  let σ := Scheme.triple x t p
  exact (foldCons base (requireAll admit) x y p).eqTrans (selectYes (xs := σ)
    ((probe admit x t p).eqTrans yes) (.equation (.proj 1 σ)))

def splitGood (h : Proof Δ (good base admit (cons x y) p)) :
    Proof Δ (.conj (good base admit y p) (.eq (.binary admit x p) .one)) := by
  let t := Term.binary (allowed base admit) y p
  let σ := Scheme.triple x t p
  let A := Formula.eq (.binary admit x p) .one
  refine split A ?_ ?_
  · have yes : Proof (A :: Δ) A := .logical (.premise .zero)
    exact .conjIntro ((allHit base admit y yes).symmEq.eqTrans (PRA.under _ h)) yes
  · have no : Proof (A.neg :: Δ) A.neg := .logical (.premise .zero)
    have z : Proof (A.neg :: Δ) (.eq (.binary (allowed base admit) (cons x y) p) .zero) :=
      (foldCons base (requireAll admit) x y p).eqTrans (selectNo (xs := σ)
        (skipTest admit t no) (.equation (.zero σ)))
    exact .absurd (.impElim (.succNotZero .zero) ((PRA.under _ h).symmEq.eqTrans z))

def keepHit (y : Term n) (yes : Proof Δ (.eq (.binary admit x p) .one)) :
    Proof Δ (.eq (filtered admit (cons x y) p) (cons x (filtered admit y p))) := by
  let t := filtered admit y p
  let σ := Scheme.triple x t p
  exact (foldCons (.zero 1) (keep admit) x y p).eqTrans (selectYes (xs := σ)
    ((probe admit x t p).eqTrans yes) (pairAt (.equation (.proj 0 σ)) (.equation (.proj 1 σ))))

def keepMiss (y : Term n) (no : Proof Δ (Formula.eq (.binary admit x p) .one).neg) :
    Proof Δ (.eq (filtered admit (cons x y) p) (filtered admit y p)) := by
  let t := filtered admit y p
  let σ := Scheme.triple x t p
  exact (foldCons (.zero 1) (keep admit) x y p).eqTrans (selectNo (xs := σ)
    (skipTest admit t no) (.equation (.proj 1 σ)))

def invariant (x p : Term n) :=
  Formula.imp (.eq (.unary base p) .one) (good base admit (filtered admit x p) p)

def start (p : Term n) : Proof Δ (invariant base admit .zero p) := by
  let σ : Fin 1 → Term n := Fin.cases p Fin.elim0
  have nil : Proof Δ (.eq (filtered admit .zero p) .zero) :=
    (foldNil (.zero 1) (keep admit) p).eqTrans (.equation (.zero σ))
  have e := (mapTwo (allowed base admit) nil (.refl p)).eqTrans (foldNil base (requireAll admit) p)
  exact .impIntro ((PRA.under _ e).eqTrans (.logical (.premise .zero)))

def grow (x : Term n) (h : Proof Δ (invariant base admit y p)) :
    Proof Δ (invariant base admit (cons x y) p) := by
  let A := Formula.eq (.binary admit x p) .one
  let B := Formula.eq (.unary base p) .one
  have prior := Proof.impElim (PRA.under B h) (.logical (.premise .zero))
  refine .impIntro (split A ?_ ?_)
  · have yes : Proof (A :: B :: Δ) A := .logical (.premise .zero)
    exact (mapTwo (allowed base admit) (keepHit admit y yes) (.refl p)).eqTrans
      ((allHit base admit _ yes).eqTrans (PRA.under _ prior))
  · have no : Proof (A.neg :: B :: Δ) A.neg := .logical (.premise .zero)
    exact (mapTwo (allowed base admit) (keepMiss admit y no) (.refl p)).eqTrans (PRA.under _ prior)

theorem sub (x p : Term n) :
    (invariant base admit (.var 0) (.var 1)).subst (slots x p) = invariant base admit x p := by
  simp only [invariant,good,filtered,Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_one,Term.subst]
  rfl

def valid (x : Term n) (h : Proof Δ (.eq (.unary base p) .one)) :
    Proof Δ (good base admit (filtered admit x p) p) :=
  .impElim (AnswerCode.Route.Plan.inductionOn (invariant base admit) (.imp (.eq _ _) (.eq _ _))
    (sub base admit) (start base admit) (fun a _ _ ih => grow base admit a ih) x p) h

open Aux Aux.Replay.Numeric
open AddressCode (ctxCode)

theorem unchanged (Γ : Ctx) (p : Nat)
    (h : ∀ A ∈ Γ, admit.eval (two (formulaCode A) p) = 1) :
    (sieve admit).eval (two (ctxCode Γ) p) = ctxCode Γ := by
  unfold ctxCode sieve
  induction Γ with
  | nil => rw [listCode_nil,Lists.fold_nil]; rfl
  | cons A Γ ih =>
    have yes := h A (by simp)
    have tail := ih (fun B b => h B (List.mem_cons_of_mem _ b))
    rw [listCode_cons,Lists.fold_cons,tail,keep,eval_ifOne,test,app₂,project,project,
      first₃,last₃,yes,ite_eq_left rfl,app₂,project,project,first₃,second₃,eval_nodeCode]

def install (P : Scheme) : Scheme := { P with allowed := allowed base admit }

def splitLaw (P : Scheme) (a b p : Term n) :
    Proof Δ ((install base admit P).splitLaw admit a b p) :=
  .impIntro (splitGood base admit (.logical (.premise .zero)))

def generate (P : Scheme) (T : (install base admit P).Templates)
    (x : Term n) (h : Proof Δ (.eq (.unary base p) .one)) :
    Template.HistoryRow P.language Δ (.unary P.width p) (.unary P.context p)
      (P.result (filtered admit x p) p) :=
  (install base admit P).generate T (valid base admit x h)

end Filter
end TimeTravelZF.Arithmetic.Certificate.MinimumFold
