import TimeTravelZF.TripAgreementWidthExistential

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Match.Width
open Script.Scan Lowering Single ZF.Bisimulation
open Commute (delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)


open TreeScan.Travel.Agreement
variable {s t : Program 2} {z : Params (Term n)} {a b l r : Term n}

open WidthScan.Compiler (rawValid moveRaw)
open Source.Clause (Rel atomProgram)
variable {x y c d w : Term n}

def Slot (Δ : List (Formula n)) (w a : Term n) :=
  Proof Δ (Internal.lower w (.unary .succ a))

def Atomic := ∀ {m : Nat} {Γ : List (Formula m)} {a b x y w : Term m} (g : Term m) (rel : Rel),
    Slot Γ w a → Slot Γ w b → Slot Γ w x → Slot Γ w y →
    Proof Γ (rawValid (.binary (atomProgram rel)
      (.binary .pairCode (.binary .pairCode a b) (.binary .pairCode x y)) g) w)

def bounds {j : Nat} (lt : j < 2) (sc : Proof Δ (fitsAt w (joinCode j a b))) :
    Slot Δ w a × Slot Δ w b := by
  have e := atomArity (Δ := Δ) j lt a b
  have le := Inst.strip (slotBound (d := w) (x := atomWidth a b) (liveEq (scopeOpen w _ _ e) sc))
  have m := maxBounds (Δ := Δ) a b
  exact ⟨extendBound le (incBound (.conjLeft m)),extendBound le (incBound (.conjRight m))⟩

def atomicCase (H : Atomic) (rel : Rel)
    (sc : Proof Δ (fitsAt w (joinCode (Orient.tag rel) a b)))
    (tc : Proof Δ (fitsAt w (joinCode (Orient.tag rel) c d))) :
    Proof Δ (rawValid (.binary (Source.Matrix.atomicCase (atomProgram rel))
      (Compare.state x y (joinCode (Orient.tag rel) a b) (joinCode (Orient.tag rel) c d)) .zero) w) := by
  have lt : Orient.tag rel < 2 := by cases rel <;> decide
  have L := bounds lt sc
  have R := bounds lt tc
  exact moveRaw (Compare.atomic x y _ _ .zero _ (Orient.tag rel)).symmEq (.refl _)
    (H _ rel L.1 L.2 R.1 R.2)

def atom (H : Atomic) (rel : Rel) (h : Data Δ s t z (joinCode (Orient.tag rel) a b)) :
    Proof Δ (goal s t z (joinCode (Orient.tag rel) a b)) := by
  have lt : Orient.tag rel < 2 := by cases rel <;> decide
  have f := Rename.atAtom (Δ := Δ) s _ lt a b z.fuel z.u
  have g := Rename.atAtom (Δ := Δ) t _ lt a b z.fuel z.v
  have p := (mapThree .ifZero (.refl z.flag) f g).eqTrans (pickJoin _ _ _ _ _ _)
  have u := (mapThree .ifZero (.refl z.flag) g f).eqTrans (pickJoin _ _ _ _ _ _)
  have room := roomChange h.room p u
  have ok := atomicCase (x := z.i) (y := z.j) H rel (fitMove p h.left) (fitMove u h.right)
  cases rel with
  | eq => exact atEntry p u (Compare.atEq room.toPosition _ _) ok
  | mem => exact atEntry p u (Compare.atMem room.toPosition _ _) ok

def rules (H : Atomic) : Rules s t := ⟨atom H,neg,join,bind⟩

def aligned (H : Atomic) : Aligned := fun _ => rules H

end TreeScan.Match.Width
end TimeTravelZF.Aux.Replay.Numeric.Internal
