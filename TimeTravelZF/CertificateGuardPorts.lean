import TimeTravelZF.CertificateSymbolicFile

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Parameter.Slot (Ports)

namespace RootCode
variable {n : Nat} {Δ : List (Formula n)} {x : Term n}
def guardThree (x : Term n) :=
  guardTerm (.binary Symbol.valid x (.numeral 3)) x (.numeral (program (.zero 3)))

def guardThreeOk (x : Term n) : Proof Δ (symbolOk (.numeral 3) (guardThree x)) := by
  refine TreeScan.Orient.split (symbolOk (.numeral 3) x) ?_ ?_
  · exact (mapTwo Symbol.valid (yes _ _ (.logical (.premise .zero))) (.refl _)).eqTrans
      (.logical (.premise .zero))
  · exact (mapTwo Symbol.valid (no _ _ (.logical (.premise .zero))) (.refl _)).eqTrans
      (fixedSymbol (.zero 3))

theorem guardThreeEval (ρ : Fin n → Nat) {f : Program 3} (h : Pattern.eval ρ x = program f) :
    Pattern.eval ρ (guardThree x) = program f := by
  have v : Pattern.eval ρ (.binary Symbol.valid x (.numeral 3)) =
      Symbol.valid.eval (two (Pattern.eval ρ x) 3) := rfl
  rw [h,(Symbol.validIff _ _).mpr ⟨f,rfl⟩] at v
  exact (guarded ρ _ _ v).trans h
end RootCode

namespace Parameter.Slot.Ports
def guarded (P : Ports) : Ports :=
  { P with
    scan := RootCode.guardThree P.scan
    ticket := RootCode.guardThree P.ticket
    reply := RootCode.guardThree P.reply }

def guardedOk (P : Ports) (k d : Nat) {Δ : List (Formula 2)} :
    (P.guarded.slots k d).Good Δ :=
  P.guarded.valid k d (RootCode.guardThreeOk _) (RootCode.guardThreeOk _) (RootCode.guardThreeOk _)
end Parameter.Slot.Ports
end TimeTravelZF.Arithmetic.Certificate
