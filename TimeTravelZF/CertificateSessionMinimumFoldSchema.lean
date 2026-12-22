import TimeTravelZF.CertificateSessionMinimumFold
import TimeTravelZF.CertificateRouteCompile

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (HistoryRow)
open AnswerCode (head rest)
open AnswerCode.Route.Compiler (transport)
open PRA.Specialize (closed)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n : Nat} {Δ : List (Formula n)} {x y e : Term n}

namespace Scheme
variable (P : Scheme)

def splitLaw (admit : Program 2) (a b p : Term n) :=
  Formula.imp (P.accepts (cons a b) p) (.conj (P.accepts b p) (.eq (.binary admit a p) .one))

def startLaw (p c : Term n) :=
  Formula.imp (P.accepts .zero p) (P.valid p c (P.result .zero p))

def singleLaw (admit : Program 2) (a p c : Term n) :=
  Formula.imp (.eq (.binary admit a p) .one) (P.valid p c (P.witness a p))

def stepLaw (a b p c : Term n) :=
  Formula.imp (P.accepts (cons a b) p) (P.valid p c (P.rule a b p))

/-- Pack the entry and suffix into one coding variable. The second variable
    carries the unchanged data. -/
def triple (a b p : Term n) : Fin 3 → Term n := Fin.cases a (Fin.cases b (Fin.cases p Fin.elim0))

def unpack (F : Formula 3) (free : QuantifierFree F) (a b p : Term n)
    (h : Proof Δ (F.subst (triple (head (cons a b)) (rest (cons a b)) p))) :
    Proof Δ (F.subst (triple a b p)) := by
  refine transport free ?_ h
  intro i
  exact Fin.cases (pairFields.tailNode a b) (Fin.cases (pairFields.headNode a b)
    (Fin.cases (.refl p) (fun j => Fin.elim0 j))) i

def stepFor (c : Term 2) : Program 3 :=
  (TreeScan.Travel.Inputs.Test.term c).apply₂ (nodeCode.apply₂ (.proj 0) (.proj 1)) (.proj 2)

def startFor (c : Term 2) : Program 1 :=
  (TreeScan.Travel.Inputs.Test.term c).apply₂ (.zero 1) (.proj 0)

def stepEq (c : Term 2) (a b p : Term n) :
    Proof Δ (.eq (.ternary (stepFor c) a b p) (c.subst (slots (cons a b) p))) := by
  let σ := triple a b p
  exact (binaryComp _ _ _ σ (pairAt (.equation (.proj 0 σ)) (.equation (.proj 1 σ)))
    (.equation (.proj 2 σ))).eqTrans (TreeScan.Travel.Inputs.Test.termEq _ c)

def startEq (c : Term 2) (p : Term n) :
    Proof Δ (.eq (.unary (startFor c) p) (c.subst (slots .zero p))) := by
  let σ : Fin 1 → Term n := Fin.cases p Fin.elim0
  exact (binaryComp _ _ _ σ (.equation (.zero σ)) (.equation (.proj 0 σ))).eqTrans
    (TreeScan.Travel.Inputs.Test.termEq _ c)

def splitAt (admit : Program 2)
    (h : Proof [] (P.splitLaw admit (head (.var (n := 2) 0)) (rest (.var 0)) (.var 1)))
    (a b p : Term n) : Proof Δ (P.splitLaw admit a b p) := by
  let F := P.splitLaw admit (.var (n := 3) 0) (.var 1) (.var 2)
  have raw := closed (Δ := Δ) (slots (cons a b) p) h
  have spec (u v : Term n) : F.subst (triple u v p) = P.splitLaw admit u v p := by
    simp only [F,splitLaw,accepts,cons,Formula.subst,Term.subst_binary,Term.subst_one,Term.subst]
    rfl
  simp only [splitLaw,accepts,cons,head,rest,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_one,Term.subst] at raw
  rw [← spec]
  exact unpack F (.imp (.eq _ _) (.conj (.eq _ _) (.eq _ _))) a b p (by rw [spec]; exact raw)

def quadruple (a b p c : Term n) : Fin 4 → Term n := Fin.cases a (triple b p c)

def stepAt (c : Term 2)
    (h : Proof [] (P.stepLaw (head (.var 0)) (rest (.var 0)) (.var 1) c))
    (a b p : Term n) : Proof Δ (P.stepLaw a b p (.ternary (stepFor c) a b p)) := by
  let F := P.stepLaw (.var (n := 4) 0) (.var 1) (.var 2) (.var 3)
  have raw := closed (Δ := Δ) (slots (cons a b) p) h
  have spec (u v r : Term n) : F.subst (quadruple u v p r) = P.stepLaw u v p r := by
    simp only [F,stepLaw,accepts,valid,Rules.ok,Scan.read,seq,witness,result,rule,arrow,cons,
      Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,numberSubst,Term.subst]
    rfl
  simp only [stepLaw,accepts,valid,Rules.ok,Scan.read,seq,witness,result,rule,arrow,cons,head,rest,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,numberSubst,Term.subst] at raw
  rw [← spec]
  refine transport (A := F) (σ := quadruple (head (cons a b)) (rest (cons a b)) p
    (c.subst (slots (cons a b) p))) (.imp (.eq _ _) (.eq _ _)) ?_ (by rw [spec]; exact raw)
  intro i
  exact Fin.cases (pairFields.tailNode a b) (Fin.cases (pairFields.headNode a b)
    (Fin.cases (.refl p) (Fin.cases (stepEq c a b p).symmEq (fun j => Fin.elim0 j)))) i

/-- Four finite, open deductions suffice for arbitrary coded list length. -/
structure Templates where
  admit : Program 2
  split : Proof [] (P.splitLaw admit (head (.var (n := 2) 0)) (rest (.var 0)) (.var 1))
  start : HistoryRow P.language [P.accepts .zero (.var (n := 2) 1)] (.unary P.width (.var 1))
    (.unary P.context (.var 1)) (P.result .zero (.var 1))
  restart : HistoryRow P.language [Formula.eq (.binary admit (.var (n := 2) 0) (.var 1)) .one]
    (.unary P.width (.var 1)) (.unary P.context (.var 1)) (P.witness (.var 0) (.var 1))
  select : HistoryRow P.language [P.accepts (cons (head (.var (n := 2) 0)) (rest (.var 0))) (.var 1)]
    (.unary P.width (.var 1)) (.unary P.context (.var 1))
    (P.rule (head (.var 0)) (rest (.var 0)) (.var 1))

def compile (T : P.Templates) : Scheme :=
  { P with empty := startFor T.start.code
           restart := TreeScan.Travel.Inputs.Test.term T.restart.code
           step := stepFor T.select.code }

def certified (T : P.Templates) : (P.compile T).RulesAt where
  tail := by
    intro m Γ a b p h
    exact ((P.splitAt T.admit T.split a b p).impElim h).conjLeft
  base := by
    intro m Γ p h
    have u : Proof [] (P.startLaw (.var 1) T.start.code) := .impIntro T.start.check
    have v := closed (Δ := Γ) (slots .zero p) u
    simp only [startLaw,accepts,valid,Rules.ok,Scan.read,seq,cons,result,
      Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst] at v
    exact P.changeCode (startEq T.start.code p) (v.impElim h)
  single := by
    intro m Γ a b p h
    have u : Proof [] (P.singleLaw T.admit (.var 0) (.var 1) T.restart.code) :=
      .impIntro T.restart.check
    have v := closed (Δ := Γ) (slots a p) u
    simp only [singleLaw,valid,Rules.ok,Scan.read,seq,cons,witness,
      Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst] at v
    exact P.changeCode (TreeScan.Travel.Inputs.Test.termEq (slots a p) T.restart.code)
      (v.impElim (((P.splitAt T.admit T.split a b p).impElim h).conjRight))
  select := by
    intro m Γ a b p h
    exact (P.stepAt T.select.code (.impIntro T.select.check) a b p).impElim h

def generate (T : P.Templates) (ok : Proof Δ (P.accepts x e)) :
    HistoryRow P.language Δ (.unary P.width e) (.unary P.context e) (P.result x e) :=
  (P.compile T).history (P.certified T) ok

end Scheme
end TimeTravelZF.Arithmetic.Certificate.MinimumFold
