import TimeTravelZF.CertificateRouteMachine

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 2000000

namespace Route

open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs.Test (correct)
variable {s e u r : Term n}

namespace Plan
variable (P : Plan)

variable {m : Nat}

theorem subWidth (σ : Fin n → Term m) (trial : Bool) (w : Term n) :
    (width trial w).subst σ = width trial (w.subst σ) := by
  cases trial <;> simp only [width, Bool.false_eq_true, ↓reduceIte, Term.subst_unary]

theorem subAddress (σ : Fin n → Term m) (trial : Bool) (t a : Term n) :
    (atAddress trial t a).subst σ = atAddress trial (t.subst σ) (a.subst σ) := by
  cases trial <;> simp only [atAddress,instanceOf,prepare,Bool.false_eq_true,↓reduceIte,
    Term.subst_binary,Term.subst_one]

theorem subItem (σ : Fin n → Term m) (x u e : Term n) :
    (P.item x u e).subst σ = P.item (x.subst σ) (u.subst σ) (e.subst σ) := by
  simp only [item,subAddress,T,clause,Assembly.conj,equals,cons,selected,bottom,index,head,rest,
    Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_zero,Term.subst_one,numberSubst]

theorem subMerge (σ : Fin n → Term m) (w g a b h r : Term n) :
    (merge w g a b h r).subst σ = merge (w.subst σ) (g.subst σ) (a.subst σ)
      (b.subst σ) (h.subst σ) (r.subst σ) := by
  simp only [merge,MP.code,combineCode,scheme,atDepth,indexCode,prepend,List.foldr_cons,
    List.foldr_nil,List.length_cons,List.length_nil,firstCode,embedCode,Assembly.row,Assembly.neg,arrow,bottom,seq,cons,
    Term.subst_binary,Term.subst_zero,numberSubst]

theorem subStart (σ : Fin n → Term m) (e : Term n) :
    (P.initial e).subst σ = P.initial (e.subst σ) := by
  simp only [initial,pack,cursor,seed,stopCode,W,G,subWidth,firstCode,embedCode,Assembly.row,
    Assembly.neg,arrow,bottom,seq,cons,Term.subst_binary,Term.subst_unary,Term.subst_zero,
    Term.subst_one,numberSubst]

theorem subUpdate (σ : Fin n → Term m) (x s e : Term n) :
    (P.update x s e).subst σ = P.update (x.subst σ) (s.subst σ) (e.subst σ) := by
  simp only [update,pack,cons,subMerge,subItem,subAddress,subWidth,W,G,T,branchCode,verdict,
    seed,proofAt,index,head,rest,Term.subst_ternary,Term.subst_binary,Term.subst_unary]

theorem subAccept (σ : Fin n → Term m) (x s e : Term n) :
    (P.accept x s e).subst σ = P.accept (x.subst σ) (s.subst σ) (e.subst σ) := by
  simp only [accept,valid,Rules.ok,Scan.read,seq,Assembly.neg,arrow,bottom,cons,subItem,
    W,G,branchCode,subWidth,flagAt,index,head,rest,Formula.subst,Term.subst_ternary,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,numberSubst]

def reflect (x s e : Term n) :
    TreeScan.Travel.Inputs.Test.Reflects
      (Fin.cases x (Fin.cases s (Fin.cases e Fin.elim0))) P.acceptTest (P.accept x s e) := by
  let σ : Fin 3 → Term n := Fin.cases x (Fin.cases s (Fin.cases e Fin.elim0))
  have h := correct σ (show QuantifierFree (P.accept (.var 0) (.var 1) (.var 2)) from
    .conj (.eq _ _) (.eq _ _))
  rw [subAccept] at h
  exact h

def runNil (e : Term n) : Proof Δ (.eq (P.run .zero e) (P.initial e)) := by
  let σ : Fin 1 → Term n := Fin.cases e Fin.elim0
  have h := TreeScan.Travel.Inputs.Test.termEq (Δ := Δ) σ (P.initial (.var 0))
  rw [subStart] at h
  exact (foldNil P.startCode P.stepCode e).eqTrans h

def runCons (x y e : Term n) :
    Proof Δ (.eq (P.run (cons x y) e) (P.update x (P.run y e) e)) := by
  let σ : Fin 3 → Term n := Fin.cases x (Fin.cases (P.run y e) (Fin.cases e Fin.elim0))
  have h := TreeScan.Travel.Inputs.Test.termEq (Δ := Δ) σ (P.update (.var 0) (.var 1) (.var 2))
  rw [subUpdate] at h
  exact (foldCons P.startCode P.stepCode x y e).eqTrans h
end Plan

end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode