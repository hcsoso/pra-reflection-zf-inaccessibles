import TimeTravelZF.CertificateSessionMinimumAmbientPack
import TimeTravelZF.CertificateSessionHistoryStartAgreement
import TimeTravelZF.CertificateGuardPorts

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (Ambient)
open Template.Standard (Admissible)
variable {n m : Nat} {Δ : List (Formula n)}


namespace AmbientData
open PathFold.Packed.Vector (pack programFor)
open Pattern (Slots)


open Parameter
namespace FramePack

def vector (S : Slot n) (z : Term n) : Fin 13 → Term n :=
  fun i => match i.val with
  | 0 => z
  | 1 => S.symbols 0
  | 2 => S.symbols 1
  | 3 => S.symbols 2
  | j+4 => S.unarySymbols j

def inputs (w g z : Term n) (σ : Slots n m) (S : Slot n) :=
  packed w g (pack (vector S z)) σ

def field (m : Nat) (i : Fin 13) (p : Term n) :=
  Term.unary (programFor (.var i)) (.unary (payload m) p)

def ternary (i : Nat) : Fin 13 := match i with
  | 0 => 1
  | 1 => 2
  | _ => 3

def unary (m : Nat) (p : Term n) (i : Nat) : Term n :=
  if h : i < 9 then field m ⟨i+4,by omega⟩ p else .zero

def readSlot (m d : Nat) (p : Term n) : Slot n :=
  ⟨d,fun i => RootCode.guardThree (field m (ternary i) p), unary m p⟩

def good (m d : Nat) (p : Term n) : (readSlot m d p).Good Δ :=
  fun _ => RootCode.guardThreeOk _

theorem fieldSub (m : Nat) (i : Fin 13) (p : Term n) (ρ : Fin n → Term 2) :
    (field m i p).subst ρ = field m i (p.subst ρ) := by
  simp only [field,Term.subst_unary]

structure Layout (S : Slot n) : Prop where
  repeatLast : ∀ i, S.symbols (i+2) = S.symbols 2
  unused : ∀ i, 9 ≤ i → S.unarySymbols i = .zero

variable {w g z p : Term n} {σ : Slots n m} {S : Slot n}

def fieldEq (e : Proof Δ (.eq p (inputs w g z σ S))) (i : Fin 13) :
    Proof Δ (.eq (field m i p) (vector S z i)) := by
  have x := (mapOne (payload m) e).eqTrans (payloadEq w g (pack (vector S z)) σ)
  exact (mapOne (programFor (.var i)) x).eqTrans
    (PathFold.Packed.Vector.recover (.var i) (vector S z))

def agreement (h : Layout S) (ok : S.Good Δ)
    (e : Proof Δ (.eq p (inputs w g z σ S))) :
    Slot.Agreement Δ (readSlot m S.arity p) S where
  arity := rfl
  symbols i := by
    have r : Proof Δ (.eq (field m (ternary i) p) (S.symbols i)) := by
      generalize hi : S.symbols i = a
      cases i with
      | zero => rw [← hi]; exact fieldEq e 1
      | succ i =>
        cases i with
        | zero => rw [← hi]; exact fieldEq e 2
        | succ i => rw [← hi,h.repeatLast i]; exact fieldEq e 3
    exact (RootCode.yes _ _ ((mapTwo Symbol.valid r (.refl _)).eqTrans (ok i))).eqTrans r
  unary i := by
    change Proof Δ (.eq (unary m p i) (S.unarySymbols i))
    unfold unary
    split
    · rename_i lt
      exact fieldEq e ⟨i+4,by omega⟩
    · rename_i big
      rw [h.unused i (Nat.le_of_not_gt big)]
      exact .refl _

end FramePack
end AmbientData
end TimeTravelZF.Arithmetic.Certificate.MinimumFold