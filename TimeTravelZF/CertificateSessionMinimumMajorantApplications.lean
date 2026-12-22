import TimeTravelZF.CertificateSessionMinimumMajorantOutputs
import TimeTravelZF.CertificateSessionMinimumMajorantFields

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant
open Coding Program Stopping PRLogic PRA Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
variable {n m k : Nat}
set_option maxHeartbeats 4000000
set_option pp.maxSteps 260

open Pattern (eval)
open MinimumFold
open AmbientData (decoder)
open AmbientData.FramePack (good readSlot)
variable {d : Nat} {Γ : Aux.F → List (Formula m)} {X Y : Aux.F → Formula m}

open Scan Assembly


abbrev RowBound {Z : Aux.F → Formula m} (p : ∀ A, ArithmeticRow (Γ A) (Z A)) :=
  Below (fun A => arithmetic (p A).raw)

namespace RowBound
variable {x y z : Aux.F → Term m} {σ : Aux.F → Fin k → Term m}

theorem endpoints {p : ∀ A, ArithmeticRow (Γ A) (.eq (x A) (y A))}
    (h : RowBound p) : Small x ∧ Small y := by
  have r := Below.rawHead (p := fun A => (p A).raw) h
  have j : Below (fun A => node 1 (node (term (x A)) (term (y A)))) := r.second
  exact ⟨j.second.first,j.second.second⟩

theorem projecting (i : Fin k) (hc : Below (fun A => context (Γ A)))
    (hs : ∀ j, Small (fun A => σ A j)) :
    RowBound (Γ := Γ) (Z := fun A => .eq (.app (.proj i) (σ A)) (σ A i))
      (fun A => .project (σ A) i) :=
  Below.annotate hc ((Below.app (f := fun _ => .proj i) (xs := σ) (.constant _) hs).pair (hs i))
    8 (.constant 1)

theorem flip {p : ∀ A, ArithmeticRow (Γ A) (.eq (x A) (y A))}
    (h : RowBound p) :
    RowBound (Γ := Γ) (Z := fun A => .eq (y A) (x A)) (fun A => (p A).symmEq) := by
  have hc := (Below.rawHead (p := fun A => (p A).raw) h).first
  have u := (endpoints h).1
  have v := (endpoints h).2
  change Below (fun A => arithmetic (p A).raw.symmEq)
  simp only [Paid.symmCode]
  exact Below.annotate hc (v.pair u) 14
    (((Below.constant _).pair (a := fun _ => .var 0) u.liftTerm).join
      (Below.join h (Below.annotate hc (u.pair u) 13 (.constant 0))))

theorem chain {p : ∀ A, ArithmeticRow (Γ A) (.eq (x A) (y A))}
    {q : ∀ A, ArithmeticRow (Γ A) (.eq (y A) (z A))}
    (h : RowBound p) (r : RowBound q) :
    RowBound (Γ := Γ) (Z := fun A => .eq (x A) (z A)) (fun A => (p A).eqTrans (q A)) :=
  Below.trans (p := fun A => (p A).raw) (q := fun A => (q A).raw)
    (Below.rawHead (p := fun A => (p A).raw) h).first (endpoints h).1 (endpoints r).2 h r


theorem unary {f : Aux.F → Program 1} {P : Program k}
    {p : ∀ A, ArithmeticRow (Γ A) (.eq (.app P (σ A)) (x A))}
    (hf : Priced f) (hs : ∀ i, Small (fun A => σ A i))
    (l : RowBound p) :
    RowBound (Γ := Γ) (Z := fun A => .eq (.app ((f A).apply₁ P) (σ A))
      (.unary (f A) (x A)))
      (fun A => .unaryApp (f A) (p A)) := by
  let fs : Arguments k 1 := .cons P (.nil)
  let u := fun A => argumentTerms (σ A) fs
  let v : Aux.F → Fin 1 → Term m := fun A => Fin.cases (x A) (Fin.elim0)
  let out := fun A => Term.app (.comp (f A) fs) (σ A)
  have hc := (Below.rawHead (p := fun A => (p A).raw) l).first
  have src : Small out := Below.app (f := fun A => .comp (f A) fs) (xs := σ)
    ((Below.constant 3).join ((Below.constant 1).join (hf.join (.constant _)))) hs
  have one : ∀ i, Small (fun A => u A i) :=
    Fin.cases ((endpoints l).1) (fun i => Fin.elim0 i)
  have two : ∀ i, Small (fun A => v A i) :=
    Fin.cases ((endpoints l).2) (fun i => Fin.elim0 i)
  let parts : ∀ A i, Proof (Γ A) (.eq (u A i) (v A i)) :=
    fun A => Fin.cases ((p A).raw) (fun i => Fin.elim0 i)
  have major := Below.annotate hc (src.pair (Below.app (f := f) (xs := u) hf one)) 8 (.constant 2)
  exact Paid.replaceRaw (f := f) (u := u) (v := v) (q := parts)
    (p := fun A => .equation (.comp (f A) fs (σ A))) src hf one two major
    (Fin.cases (l) (fun i => Fin.elim0 i))


theorem binary {f : Aux.F → Program 2} {P Q : Program k}
    {p : ∀ A, ArithmeticRow (Γ A) (.eq (.app P (σ A)) (x A))}
    {q : ∀ A, ArithmeticRow (Γ A) (.eq (.app Q (σ A)) (y A))}
    (hf : Priced f) (hs : ∀ i, Small (fun A => σ A i))
    (l : RowBound p) (b : RowBound q) :
    RowBound (Γ := Γ) (Z := fun A => .eq (.app ((f A).apply₂ P Q) (σ A))
      (.binary (f A) (x A) (y A)))
      (fun A => .binaryApp (f A) (p A) (q A)) := by
  let fs : Arguments k 2 := .cons P (.cons Q (.nil))
  let u := fun A => argumentTerms (σ A) fs
  let v : Aux.F → Fin 2 → Term m := fun A => Fin.cases (x A) (Fin.cases (y A) (Fin.elim0))
  let out := fun A => Term.app (.comp (f A) fs) (σ A)
  have hc := (Below.rawHead (p := fun A => (p A).raw) l).first
  have src : Small out := Below.app (f := fun A => .comp (f A) fs) (xs := σ)
    ((Below.constant 3).join ((Below.constant 2).join (hf.join (.constant _)))) hs
  have one : ∀ i, Small (fun A => u A i) :=
    Fin.cases ((endpoints l).1) (Fin.cases ((endpoints b).1) (fun i => Fin.elim0 i))
  have two : ∀ i, Small (fun A => v A i) :=
    Fin.cases ((endpoints l).2) (Fin.cases ((endpoints b).2) (fun i => Fin.elim0 i))
  let parts : ∀ A i, Proof (Γ A) (.eq (u A i) (v A i)) :=
    fun A => Fin.cases ((p A).raw) (Fin.cases ((q A).raw) (fun i => Fin.elim0 i))
  have major := Below.annotate hc (src.pair (Below.app (f := f) (xs := u) hf one)) 8 (.constant 2)
  exact Paid.replaceRaw (f := f) (u := u) (v := v) (q := parts)
    (p := fun A => .equation (.comp (f A) fs (σ A))) src hf one two major
    (Fin.cases (l) (Fin.cases (b) (fun i => Fin.elim0 i)))


theorem ternary {f : Aux.F → Program 3} {P Q R : Program k}
    {p : ∀ A, ArithmeticRow (Γ A) (.eq (.app P (σ A)) (x A))}
    {q : ∀ A, ArithmeticRow (Γ A) (.eq (.app Q (σ A)) (y A))}
    {r : ∀ A, ArithmeticRow (Γ A) (.eq (.app R (σ A)) (z A))}
    (hf : Priced f) (hs : ∀ i, Small (fun A => σ A i))
    (l : RowBound p) (b : RowBound q) (c : RowBound r) :
    RowBound (Γ := Γ) (Z := fun A => .eq (.app ((f A).apply₃ P Q R) (σ A))
      (.ternary (f A) (x A) (y A) (z A)))
      (fun A => .ternaryApp (f A) (p A) (q A) (r A)) := by
  let fs : Arguments k 3 := .cons P (.cons Q (.cons R (.nil)))
  let u := fun A => argumentTerms (σ A) fs
  let v : Aux.F → Fin 3 → Term m := fun A => Fin.cases (x A) (Fin.cases (y A) (Fin.cases (z A) (Fin.elim0)))
  let out := fun A => Term.app (.comp (f A) fs) (σ A)
  have hc := (Below.rawHead (p := fun A => (p A).raw) l).first
  have src : Small out := Below.app (f := fun A => .comp (f A) fs) (xs := σ)
    ((Below.constant 3).join ((Below.constant 3).join (hf.join (.constant _)))) hs
  have one : ∀ i, Small (fun A => u A i) :=
    Fin.cases ((endpoints l).1) (Fin.cases ((endpoints b).1) (Fin.cases ((endpoints c).1) (fun i => Fin.elim0 i)))
  have two : ∀ i, Small (fun A => v A i) :=
    Fin.cases ((endpoints l).2) (Fin.cases ((endpoints b).2) (Fin.cases ((endpoints c).2) (fun i => Fin.elim0 i)))
  let parts : ∀ A i, Proof (Γ A) (.eq (u A i) (v A i)) :=
    fun A => Fin.cases ((p A).raw) (Fin.cases ((q A).raw) (Fin.cases ((r A).raw) (fun i => Fin.elim0 i)))
  have major := Below.annotate hc (src.pair (Below.app (f := f) (xs := u) hf one)) 8 (.constant 2)
  exact Paid.replaceRaw (f := f) (u := u) (v := v) (q := parts)
    (p := fun A => .equation (.comp (f A) fs (σ A))) src hf one two major
    (Fin.cases (l) (Fin.cases (b) (Fin.cases (c) (fun i => Fin.elim0 i))))

end RowBound
end TimeTravelZF.Arithmetic.Certificate.Majorant
