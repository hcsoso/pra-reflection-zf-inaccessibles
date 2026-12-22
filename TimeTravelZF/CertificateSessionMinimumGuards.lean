import TimeTravelZF.CertificateSessionMinimumCodes
import TimeTravelZF.CertificateListInduction
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open AddressCode (ctxCode)
variable {n d : Nat} {Δ : List (Formula n)}


namespace Search
open RootCode (guardTerm)

def guard (d : Nat) (x : Term n) :=
  guardTerm (.binary Symbol.valid x (.numeral d)) x (.numeral (program (.zero d)))

def safe (d : Nat) (u : Program 2) :=
  RootCode.guardP.apply₃ (Symbol.valid.apply₂ u (constNat 2 d)) u
    (constNat 2 (program (.zero d)))

def safeEq (d : Nat) (u : Program 2) (x p : Term n) :
    Proof Δ (.eq (.binary (safe d u) x p) (guard d (.binary u x p))) := by
  let σ := slots x p
  exact ternaryComp RootCode.guardP _ _ _ σ
    (binaryComp Symbol.valid _ _ σ (.refl _) (constantAt d σ))
    (.refl _) (constantAt _ σ)

def safeOk (d : Nat) (u : Program 2) (x p : Term n) :
    Proof Δ (symbolOk (.numeral d) (.binary (safe d u) x p)) := by
  let a := Term.binary u x p
  refine (mapTwo Symbol.valid (safeEq d u x p) (.refl _)).eqTrans ?_
  refine TreeScan.Orient.split (symbolOk (.numeral d) a) ?_ ?_
  · exact (mapTwo Symbol.valid (RootCode.yes _ _ (.logical (.premise .zero))) (.refl _)).eqTrans
      (.logical (.premise .zero))
  · exact (mapTwo Symbol.valid (RootCode.no _ _ (.logical (.premise .zero))) (.refl _)).eqTrans
      (fixedSymbol (.zero d))

theorem safeCompiles {u : Program 2} {f : Aux.F → Program d} {p : Nat} {Γ : Ctx}
    (h : compiles u f p Γ) : compiles (safe d u) f p Γ := by
  intro A a
  rw [safe,app₃,app₂,eval_constNat,h A a,(Symbol.validIff _ _).mpr ⟨f A,rfl⟩,
    RootCode.guardP,eval_ifOne,project,first₃,ite_eq_left rfl,project,second₃]

variable (S : Search d)

def guarded : Search d := ⟨S.base,safe d S.test,safe d S.take⟩
def proper (x p : Term n) := symbolOk (.numeral d) (S.guarded.symbol x p)

theorem subProper (x p : Term n) :
    (S.proper (.var (n := 2) 0) (.var 1)).subst (slots x p) = S.proper x p := by
  simp only [proper,symbolOk,symbol,Formula.subst,Term.subst_binary,Term.subst_one,numberSubst,Term.subst]
  rfl

def start (p : Term n) : Proof Δ (S.proper .zero p) :=
  (mapTwo Symbol.valid (S.guarded.nilEq p) (.refl _)).eqTrans (fixedSymbol S.base)

def grow (x y p : Term n) (h : Proof Δ (S.proper y p)) :
    Proof Δ (S.proper (cons x y) p) :=
  (mapTwo Symbol.valid (S.guarded.consEq x y p) (.refl _)).eqTrans
    (JournalCode.selectOk d (safeOk d S.test x p) (safeOk d S.take x p) h)

def valid (x p : Term n) : Proof Δ (S.proper x p) := by
  let c := Test.code (S.proper (.var (n := 2) 0) (.var 1))
  have read : ∀ {j : Nat} (a z : Term j), Test.Reflects (slots a z) c (S.proper a z) := by
    intro j a z
    rw [← S.subProper]
    exact Test.correct _ (.eq _ _)
  exact (read x p).take (ListInduction.run c
    (fun z => (read .zero z).give (S.start z))
    (fun a b z h => (read (cons a b) z).give (S.grow a b z ((read b z).take h))) x p)

def strip (x p : Term n) :
    Proof Δ (.eq (guard d (S.guarded.symbol x p)) (S.guarded.symbol x p)) :=
  RootCode.yes _ _ (S.valid x p)

theorem guardedEq {test take : Aux.F → Program d} {p : Nat} {Γ : Ctx}
    (ht : compiles S.test test p Γ) (ha : compiles S.take take p Γ) :
    S.guarded.machine.eval (two (ctxCode Γ) p) = program (choose test take S.base Γ) :=
  S.guarded.machineEq (safeCompiles ht) (safeCompiles ha)

open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
open Pattern (eval)

def legacy (u : Term 1) : Search 1 :=
  ⟨GateCode.fallback,(Test.term u).apply₁ (.proj 0),constNat 2 (program (constNat 1 1))⟩

theorem legacyChoice (Γ : Ctx) :
    choose Minimum.Gate.code (fun _ => constNat 1 1) GateCode.fallback Γ = GateCode.chain Γ := by
  unfold GateCode.chain
  induction Γ with
  | nil => rfl
  | cons A Γ ih => rw [choose,Minimum.Gate.chain,ih]

theorem legacyEq {u : Term 1}
    (h : ∀ A, eval (Descend.single (formulaCode A)) u = program (Minimum.Gate.code A))
    (Γ : Ctx) (p : Nat) :
    (legacy u).guarded.machine.eval (two (ctxCode Γ) p) = program (GateCode.chain Γ) := by
  rw [← legacyChoice]
  apply (legacy u).guardedEq (test := Minimum.Gate.code) (take := fun _ => constNat 1 1)
  · intro A _
    exact h A
  · intro A _
    exact eval_constNat _ _

def legacyTake (u : Term 1) (x p : Term n) :
    Proof Δ (.eq (.binary (legacy u).guarded.take x p) (.numeral (program (constNat 1 1)))) := by
  have e := constantAt (Δ := Δ) (program (constNat 1 1)) (slots x p)
  have ok := (mapTwo Symbol.valid e (.refl _)).eqTrans (fixedSymbol (constNat 1 1))
  exact (safeEq 1 (legacy u).take x p).eqTrans ((RootCode.yes _ _ ok).eqTrans e)

theorem compileLegacy : ∃ S : Search 1, ∀ Γ : Ctx, ∀ p : Nat,
    S.guarded.machine.eval (two (ctxCode Γ) p) = program (GateCode.chain Γ) := by
  obtain ⟨u,h⟩ := GateCode.singleGate
  exact ⟨legacy u,legacyEq h⟩

end Search
end TimeTravelZF.Arithmetic.Certificate.MinimumFold
