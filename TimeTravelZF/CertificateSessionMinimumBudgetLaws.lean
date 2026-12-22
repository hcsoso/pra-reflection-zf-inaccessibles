import TimeTravelZF.CertificateSessionMinimumBudget

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {m j : Nat}


set_option maxHeartbeats 30000
open Pattern (extend)
variable {x y z : Slot 2 → Term m} {A B : Slot 2 → Formula m}

def term1 {f : Slot 2 → Program 1} (a : Head f) (hx : Item x) :
    Item (fun S => Term.unary (f S) (x S)) := by
  refine (a.pair hx).map ?_
  intro S T _ e
  unfold Term.unary
  apply Shared.app
  · exact e.1
  intro j
  exact Fin.cases (e.2) (fun j => Fin.elim0 j) j

def term2 {f : Slot 2 → Program 2} (a : Head f) (hx : Item x) (hy : Item y) :
    Item (fun S => Term.binary (f S) (x S) (y S)) := by
  refine ((a.pair hx).pair hy).map ?_
  intro S T _ e
  unfold Term.binary
  apply Shared.app
  · exact e.1.1
  intro j
  exact Fin.cases (e.1.2) (Fin.cases (e.2) (fun j => Fin.elim0 j)) j

def term3 {f : Slot 2 → Program 3} (a : Head f) (hx : Item x) (hy : Item y) (hz : Item z) :
    Item (fun S => Term.ternary (f S) (x S) (y S) (z S)) := by
  refine (((a.pair hx).pair hy).pair hz).map ?_
  intro S T _ e
  unfold Term.ternary
  apply Shared.app
  · exact e.1.1.1
  intro j
  exact Fin.cases (e.1.1.2) (Fin.cases (e.1.2) (Fin.cases (e.2) (fun j => Fin.elim0 j))) j

def eqLaw (a : Item x) (b : Item y) :
    Law (fun S => .eq (x S) (y S)) := by
  refine (a.pair b).map ?_
  intro S T _ e σ
  have h := congr (congrArg equals (e.1 (σ 0))) (e.2 (σ 0))
  simp only [Slot.form,Template.Encoding.form]
  exact h

def impLaw (a : Law A) (b : Law B) :
    Law (fun S => .imp (A S) (B S)) := by
  refine (a.pair b).map ?_
  intro S T _ e σ
  have h := congr (congrArg arrow (e.1 σ)) (e.2 σ)
  simp only [Slot.form,Template.Encoding.form]
  exact h

def conjLaw (a : Law A) (b : Law B) :
    Law (fun S => .conj (A S) (B S)) := by
  refine (a.pair b).map ?_
  intro S T _ e σ
  have h := congr (congrArg Assembly.conj (e.1 σ)) (e.2 σ)
  simp only [Slot.form,Template.Encoding.form]
  exact h

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared