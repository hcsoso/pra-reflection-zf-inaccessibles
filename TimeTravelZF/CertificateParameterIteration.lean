import TimeTravelZF.CertificateParameterHistory

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly Walk
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template
open Template.Standard (Stable Admissible Populated)
open HistoryInduction (Language Family member more instanceFor)
variable {m : Nat} {Δ : List (Formula 2)} {w g a : Term 2} {σ : Slots 2 m}
variable {L : Language}
variable (slot : Slot 2)

def iterate (d : Nat) := Program.recNat (.proj (0 : Fin 1)) (marker d)

def unroll (d : Nat) (x y : Term m) :=
  let xs : Fin 1 → Term m := Fin.cases y Fin.elim0
  Proof.equation (Δ := []) (.recSucc (.proj (0 : Fin 1)) (marker d) xs x)

def iterCode := recursion (.numeral (program (.proj (0 : Fin 1)))) slot.symbol

def runAt (x y : Term 2) :=
  appCode (.numeral 2) slot.iterCode (cons x (cons y .zero))

def command (x y z : Term 2) :=
  appCode (.numeral 3) slot.symbol (cons x (cons y (cons z .zero)))

theorem iterEq : slot.code (iterate slot.arity) = slot.iterCode := by
  rw [iterate,code,replaceMarker]
  rfl

def policyReduction (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (x y : Term m) :
    let a := slot.expr (σ 0) x
    let b := slot.expr (σ 0) y
    Row Δ w (G.tail 0)
      (equals (slot.runAt (successorCode a) b) (slot.command a (slot.runAt a b) b)) := by
  let a := slot.expr (σ 0) x
  let b := slot.expr (σ 0) y
  let f := iterate slot.arity
  have r : Row Δ w (G.tail 0)
      (equals (appCode (.numeral 2) (slot.code f) (cons (successorCode a) (cons b .zero)))
        (appCode (.numeral 3) (slot.code (marker slot.arity))
          (cons a (cons (appCode (.numeral 2) (slot.code f) (cons a (cons b .zero)))
            (cons b .zero))))) :=
    slot.reuse ok v G (unroll slot.arity x y) trivial
  unfold f at r
  rw [slot.iterEq,slot.replaceMarker] at r
  exact r

/-- The special composition itself may never be unfolded as the dummy zero program. -/
theorem unsafeMarker (d : Nat) (xs : Fin 3 → Term m) :
    ¬ safeEq d (.comp (.zero d) (blanks d) xs) :=
  fun h => h ⟨rfl,rfl⟩

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
