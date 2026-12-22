import TimeTravelZF.CertificateRouteInduction

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (HistoryRow)
open AnswerCode (head rest)
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n : Nat} {Δ : List (Formula n)} {x y e s : Term n}

/-- The parameter carries all data fixed throughout selection. The claim and
    its proof may depend on the entire remaining suffix. -/
structure Scheme where
  language : HistoryInduction.Language
  width : Program 1
  context : Program 1
  allowed : Program 2
  claim : Program 2
  entry : Program 2
  empty : Program 1
  restart : Program 2
  step : Program 3

namespace Scheme
variable (P : Scheme)
def accepts (x e : Term n) := Formula.eq (.binary P.allowed x e) .one
def valid (e c a : Term n) := (rules P.language).ok c (.unary P.width e) (.unary P.context e) a
def result (x e : Term n) := Term.binary P.claim x e
def witness (x e : Term n) := Term.binary P.entry x e
def rule (x y e : Term n) :=
  arrow (P.witness x e) (arrow (P.result y e) (P.result (cons x y) e))

/-- Each individual row is verified by the history checker. -/
structure RulesAt where
  tail : ∀ {m : Nat} {Γ : List (Formula m)} {a b p : Term m},
    Proof Γ (P.accepts (cons a b) p) → Proof Γ (P.accepts b p)
  base : ∀ {m : Nat} {Γ : List (Formula m)} {p : Term m},
    Proof Γ (P.accepts .zero p) → Proof Γ (P.valid p (.unary P.empty p) (P.result .zero p))
  single : ∀ {m : Nat} {Γ : List (Formula m)} {a b p : Term m},
    Proof Γ (P.accepts (cons a b) p) →
    Proof Γ (P.valid p (.binary P.restart a p) (P.witness a p))
  select : ∀ {m : Nat} {Γ : List (Formula m)} {a b p : Term m},
    Proof Γ (P.accepts (cons a b) p) →
    Proof Γ (P.valid p (.ternary P.step a b p) (P.rule a b p))

def combine (x y e r : Term n) :=
  MP.code (P.result y e) (MP.code (P.witness x e) (.ternary P.step x y e) (.binary P.restart x e)) r

def initial (e : Term n) := cons .zero (.unary P.empty e)
def update (x s e : Term n) := cons (cons x (head s)) (P.combine x (head s) e (rest s))
def startCode := TreeScan.Travel.Inputs.Test.term (P.initial (.var (n := 1) 0))
def stepCode := TreeScan.Travel.Inputs.Test.term (P.update (.var (n := 3) 0) (.var 1) (.var 2))
def run (x e : Term n) := Term.binary (Lists.fold P.startCode P.stepCode) x e
def output (x e : Term n) := rest (P.run x e)

def nilEq (e : Term n) : Proof Δ (.eq (P.run .zero e) (P.initial e)) := by
  let σ : Fin 1 → Term n := Fin.cases e Fin.elim0
  have h := termEq (Δ := Δ) σ (P.initial (.var 0))
  simp only [initial,cons,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst] at h
  exact (foldNil P.startCode P.stepCode e).eqTrans h

def consEq (x y e : Term n) :
    Proof Δ (.eq (P.run (cons x y) e) (P.update x (P.run y e) e)) := by
  let σ : Fin 3 → Term n := Fin.cases x (Fin.cases (P.run y e) (Fin.cases e Fin.elim0))
  have h := termEq (Δ := Δ) σ (P.update (.var 0) (.var 1) (.var 2))
  simp only [update,combine,MP.code,result,witness,head,rest,cons,Term.subst_ternary,
    Term.subst_binary,Term.subst_unary,numberSubst,Term.subst] at h
  exact (foldCons P.startCode P.stepCode x y e).eqTrans h

def merge (rulesAt : P.RulesAt) (h : Proof Δ (P.accepts (cons x y) e))
    (prior : Proof Δ (P.valid e (P.output y e) (P.result y e))) :
    Proof Δ (P.valid e (P.combine x y e (P.output y e)) (P.result (cons x y) e)) :=
  MP.execute (rules P.language).last
    (MP.execute (rules P.language).last (rulesAt.select h) (rulesAt.single h)) prior

def changeCode {c d a : Term n} (eq : Proof Δ (.eq c d)) (r : Proof Δ (P.valid e d a)) :
    Proof Δ (P.valid e c a) :=
  (mapOne (course (Scan.step (rules P.language).scanner)) eq).eqTrans r

def invariant (x e : Term n) := Formula.conj (.eq (head (P.run x e)) x)
  (.imp (P.accepts x e) (P.valid e (P.output x e) (P.result x e)))

def baseCase (rulesAt : P.RulesAt) (e : Term n) : Proof Δ (P.invariant .zero e) := by
  have h := P.nilEq (Δ := Δ) e
  refine .conjIntro ((mapOne tailP h).eqTrans (pairFields.tailNode _ _)) (.impIntro ?_)
  exact P.changeCode ((mapOne headP (PRA.under _ h)).eqTrans (pairFields.headNode _ _))
    (rulesAt.base (.logical (.premise .zero)))

def stepCase (rulesAt : P.RulesAt) (x : Term n)
    (ih : Proof Δ (P.invariant y e)) : Proof Δ (P.invariant (cons x y) e) := by
  have h := P.consEq (Δ := Δ) x y e
  have index := Proof.conjLeft ih
  have eq : Proof Δ (.eq (P.output (cons x y) e) (P.combine x y e (P.output y e))) := by
    refine ((mapOne headP h).eqTrans (pairFields.headNode _ _)).eqTrans ?_
    exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode
      (mapTwo P.claim index (.refl _)) (mapTwo .nodeCode
        (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode
          (mapThree P.step (.refl _) index (.refl _)) (.refl _)))) (.refl _)))
  refine .conjIntro (((mapOne tailP h).eqTrans (pairFields.tailNode _ _)).eqTrans
    (mapTwo .nodeCode (.refl _) index)) (.impIntro ?_)
  have now : Proof (P.accepts (cons x y) e :: Δ) (P.accepts (cons x y) e) := .logical (.premise .zero)
  exact P.changeCode (PRA.under _ eq)
    (P.merge rulesAt now (.impElim (PRA.under _ (.conjRight ih)) (rulesAt.tail now)))

theorem sub (x e : Term n) :
    (P.invariant (.var 0) (.var 1)).subst (slots x e) = P.invariant x e := by
  simp only [invariant,accepts,valid,Rules.ok,Scan.read,seq,cons,output,run,result,head,rest,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst,slots,Fin.cases_zero]
  rfl

def checked (rulesAt : P.RulesAt) (x e : Term n) : Proof Δ (P.invariant x e) :=
  AnswerCode.Route.Plan.inductionOn P.invariant (.conj (.eq _ _) (.imp (.eq _ _) (.eq _ _)))
    P.sub (P.baseCase rulesAt) (fun a _ _ ih => P.stepCase rulesAt a ih) x e

def history (rulesAt : P.RulesAt) (ok : Proof Δ (P.accepts x e)) :
    HistoryRow P.language Δ (.unary P.width e) (.unary P.context e) (P.result x e) :=
  ⟨P.output x e, .impElim (.conjRight (P.checked rulesAt x e)) ok⟩

end Scheme
end TimeTravelZF.Arithmetic.Certificate.MinimumFold
