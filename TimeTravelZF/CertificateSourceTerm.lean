import TimeTravelZF.CertificateArchive

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SourceProgram
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

/-! The log stores an arithmetic formula in the auxiliary language.
The required symbol is the program that builds that formula, including
its literal programs at variable occurrences. -/
abbrev P := Program 2
def binary (j : Nat) (u v : P) := Target.wrapP 3 (Target.wrapP 2
  (Target.wrapP j (Target.pair u (Target.pair v (Target.c 0)))))
def tagged (i : Nat) (u : P) := binary (program .nodeCode) (Target.c (program (Source.Quote.lit i))) u
def paired := binary (program .pairCode)
def literal := Target.iterate (program (.zero 2)) Fuel.step

theorem literalEq (i : Nat) :
    literal.eval (Fin.cases i Fin.elim0) = program (Source.Quote.lit i) := by
  induction i with
  | zero => exact Target.iterZero _ _
  | succ i ih =>
    let F := Fuel.step
    change (Target.iterate _ F).eval _ = _
    rw [Target.iterSucc]
    change (Target.wrapP 3 (Target.wrapP 1 (Target.wrapP (program .succ)
      (Target.pair (.proj 1) (Target.c 0))))).eval _ = _
    rw [wrapEq,wrapEq,wrapEq,pairEq,project,last₂,cEq]
    unfold literal at ih
    rw [ih]
    rfl

def applied (f u v : Nat) := node 3 (node 2 (node f (node u (node v 0))))
def tagCode (i u : Nat) := applied (program .nodeCode) (program (Source.Quote.lit i)) u
def pairCodeOf (u v : Nat) := applied (program .pairCode) u v

theorem binaryEq (j : Nat) (u v : P) (ρ : Fin 2 → Nat) :
    (binary j u v).eval ρ = applied j (u.eval ρ) (v.eval ρ) := by
  simp only [binary,wrapEq,pairEq,cEq,applied]
theorem taggedEq (i : Nat) (u : P) (ρ : Fin 2 → Nat) :
    (tagged i u).eval ρ = tagCode i (u.eval ρ) := by rw [tagged,binaryEq,cEq]; rfl
theorem pairedEq (u v : P) (ρ : Fin 2 → Nat) :
    (paired u v).eval ρ = pairCodeOf (u.eval ρ) (v.eval ρ) := binaryEq _ _ _ _

def termStep :=
  let pair := paired (fetch Target.l W) (fetch Target.r W)
  choose 0 (tagged 0 (literal.apply₁ Target.raw))
    (choose 1 (Target.c (program (Source.Quote.num .zero)))
      (choose 2 (tagged 2 (fetch Target.raw W))
        (choose 3 (tagged 3 pair) (tagged 4 pair))))
def termP := scan termStep
def T (x : Nat) := atKey termStep x 0

theorem termNode (i x : Nat) :
    T (node i x) =
      if i = 0 then tagCode 0 (program (Source.Quote.lit x))
      else if i = 1 then program (Source.Quote.num .zero)
      else if i = 2 then tagCode 2 (T x)
      else tagCode (if i = 3 then 3 else 4) (pairCodeOf (T (unpair x).1) (T (unpair x).2)) := by
  obtain ⟨a,b,rfl⟩ : ∃ a b, x = Coding.pair a b := ⟨_,_,(pair_unpair _).symm⟩
  unfold T
  rw [evalScan]
  change (choose 0 _ (choose 1 _ (choose 2 _ (choose 3 _ _)))).eval
    (Indexed.env termStep _ _) = _
  simp only [choice,taggedEq,pairedEq,cEq,app₁,Target.rawAt,literalEq,previous,
    previousL,previousR,unpair_pair]
  split <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> rfl

theorem appCodeEq (f u v : P) :
    applied (program f) (program u) (program v) = program (f.apply₂ u v) := rfl

theorem tagEq (i : Nat) (u : P) :
    tagCode i (program u) = program (Lowering.fixed i u) :=
  appCodeEq .nodeCode (Source.Quote.lit i) u

theorem mkEq (u v : P) :
    pairCodeOf (program u) (program v) = program (Source.Quote.mk u v) :=
  appCodeEq .pairCode u v

theorem termEq (t : Signed.Term) :
    T t.code = program (Source.Quote.num (Aux.subTerm Signed.Term.var t)) := by
  induction t with
  | var i => rw [Signed.Term.code,termNode]; exact tagEq 0 _
  | zero => rw [Signed.Term.code,termNode]; exact ite_eq_right (by decide : (1:Nat) ≠ 0) |>.trans (ite_eq_left rfl)
  | succ a ih => rw [Signed.Term.code,termNode,ih]; exact tagEq 2 _
  | add a b l r | mul a b l r => rw [Signed.Term.code,termNode,unpair_pair,l,r,mkEq]; exact tagEq _ _

end TimeTravelZF.Arithmetic.Certificate.SourceProgram