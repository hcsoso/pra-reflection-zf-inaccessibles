import TimeTravelZF.CertificateDescend

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Descend
open Program Stopping Coding PRLogic
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open ArithTransfer Rows
open Source.Quote (addr)
open Traversal (Rules)
open Aux.Union (tail)
variable {n m k : Nat} {Γ : Ctx} {A B : Signed.Formula} {f : Rules}

theorem Both.readAt {σ : Nat → Num} (p : Both f A) (e : σ = Signed.Term.var)
    (h : Inputs n m k 0 σ Γ) (ht : A.arity ≤ k) (hk : k < n)
    (l : leastInductive k ∈ Γ) (a : object k A ∈ Γ)
    (b : (numeric σ A).neg ∈ Γ) :
    Computes f false k A Γ ((formulas A).read h ht hk l a b).erase := by
  subst σ
  exact p.read h ht hk l a b

theorem Both.giveAt {σ : Nat → Num} (p : Both f A) (e : σ = Signed.Term.var)
    (h : Inputs n m k 0 σ Γ) (ht : A.arity ≤ k) (hk : k < n)
    (l : leastInductive k ∈ Γ) (a : numeric σ A ∈ Γ)
    (b : (object k A).neg ∈ Γ) :
    Computes f true k A Γ ((formulas A).give h ht hk l a b).erase := by
  subst σ
  exact p.give h ht hk l a b

structure Binder (f : Rules) : Prop where
  read : ∀ {n m k : Nat} {Γ : Ctx} {A : Signed.Formula}
    (l : leastInductive k ∈ Γ)
    (a : object k (.ex A) ∈ Γ)
    (b : (numeric Signed.Term.var (.ex A)).neg ∈ Γ)
    (u : Der (n+1) (m+1) (represents (.var 0) 0 :: object (k+1) A ::
      (numeric (under Signed.Term.var) A).neg :: (Γ.map F.lift).map F.liftN)),
    Computes f false (k+1) A (represents (.var 0) 0 :: object (k+1) A ::
      (numeric (under Signed.Term.var) A).neg :: (Γ.map F.lift).map F.liftN) u.erase →
    Computes f false k (.ex A) Γ (readBinder l a b u).erase
  give : ∀ {n m k : Nat} {Γ : Ctx} {A : Signed.Formula}
    (hk : k < n) (l : leastInductive k ∈ Γ)
    (a : numeric Signed.Term.var (.ex A) ∈ Γ)
    (b : (object k (.ex A)).neg ∈ Γ)
    (u : Der (n+1) (m+1) (represents (.var 0) 0 :: numeric (under Signed.Term.var) A ::
      (object (k+1) A).neg :: (Γ.map F.lift).map F.liftN)),
    Computes f true (k+1) A (represents (.var 0) 0 :: numeric (under Signed.Term.var) A ::
      (object (k+1) A).neg :: (Γ.map F.lift).map F.liftN) u.erase →
    Computes f true k (.ex A) Γ (giveBinder hk l a b u).erase

theorem existential (rule : Binder f) (p : Both f A) : Both f (.ex A) := by
  constructor
  · intro n m k Γ h ht hk l a b
    have l' := upN (upMem l)
    rw [leastShift, leastNumberShift] at l'
    simp only [Signed.Formula.arity] at ht
    exact rule.read l a b _ (p.readAt Matrix.underVar
      (h.bind (List.mem_cons_self ..)
        (fun _ q => List.mem_cons_of_mem _ (tail (upN (upMem q))))) (by omega) (by omega)
      (List.mem_cons_of_mem _ (tail l')) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (tail (List.mem_cons_self ..)))
  · intro n m k Γ h ht hk l a b
    have l' := upN (upMem l)
    rw [leastShift, leastNumberShift] at l'
    simp only [Signed.Formula.arity] at ht
    exact rule.give hk l a b _ (p.giveAt Matrix.underVar
      (h.bind (List.mem_cons_self ..)
        (fun _ q => List.mem_cons_of_mem _ (tail (upN (upMem q))))) (by omega) (by omega)
      (List.mem_cons_of_mem _ (tail l')) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (tail (List.mem_cons_self ..)))

theorem recurse (leaf : ∀ a, Both f (.atom a)) (neg : NegRule f) (conj : ConjRule f)
    (ex : Binder f) (A : Signed.Formula) : Both f A := by
  induction A with
  | atom a => exact leaf a
  | neg _ p => exact negative neg p
  | conj _ _ p q => exact conjunction conj p q
  | ex _ p => exact existential ex p

open Scan (cons)
open TreeScan.Travel.Inputs
open TupleCode (binaryEval)
open Pattern (eval consEval numeralEval)
def seed : Term 2 :=
  cons (.var 1) (cons .zero (cons (.var 0) OpenCode.context))
def proof (f : Rules) : Term 2 := .binary f.execute (.var 1) seed

theorem proofEq (p : Both f A) (ok : A.arity ≤ k) : OpenCode.Reads A ok (proof f) := by
  intro data hl ho hn
  have h := p.read data ok (Nat.lt_succ_self _) hl ho hn
  have e : eval (two k A.code) (.var 1) = A.code := rfl
  rw [proof,binaryEval,seed,consEval,consEval,consEval,GroupCode.varEq,e,
    OpenCode.contextEq,TupleCode.zeroEval]
  exact Traversal.Rules.correct h

end TimeTravelZF.Arithmetic.Certificate.Descend