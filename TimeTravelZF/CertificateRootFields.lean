import TimeTravelZF.CertificateRootGuard

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.RootCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b : Term n}




def gate (x : Term n) :=
  guardTerm (.binary Symbol.valid x .one) x (.numeral (program (.zero 1)))

def gateOk (x : Term n) : Proof Δ (symbolOk .one (gate x)) := by
  refine TreeScan.Orient.split (symbolOk .one x) ?_ ?_
  · exact (mapTwo Symbol.valid (yes _ _ (.logical (.premise .zero))) (.refl _)).eqTrans
      (.logical (.premise .zero))
  · exact (mapTwo Symbol.valid (no _ _ (.logical (.premise .zero))) (.refl _)).eqTrans
      (fixedSymbol (.zero 1))

theorem gateEval (ρ : Fin n → Nat) {f : Program 1} (h : Pattern.eval ρ x = program f) :
    Pattern.eval ρ (gate x) = program f := by
  have v : Pattern.eval ρ (.binary Symbol.valid x .one) =
      Symbol.valid.eval (two (Pattern.eval ρ x) 1) := rfl
  rw [h,(Symbol.validIff _ _).mpr ⟨f,rfl⟩] at v
  exact (guarded ρ _ _ v).trans h

def record (w x : Term n) :=
  guardTerm (.binary Sentence.valid x w) x bottom

def recordOk (w x : Term n) : Proof Δ (well w (record w x)) := by
  refine TreeScan.Orient.split (well w x) ?_ ?_
  · exact Translation.moveWell (yes _ _ (.logical (.premise .zero))) (.logical (.premise .zero))
  · exact Translation.moveWell (no _ _ (.logical (.premise .zero))) (bottomOk _)

theorem recordEval (ρ : Fin n → Nat) {r : Nat} (A : Formula r)
    (hw : Pattern.eval ρ w = r) (hx : Pattern.eval ρ x = formula A) :
    Pattern.eval ρ (record w x) = Pattern.eval ρ x := by
  have v : Pattern.eval ρ (.binary Sentence.valid x w) =
      Sentence.V (Pattern.eval ρ x) (Pattern.eval ρ w) := rfl
  rw [hw,hx,Sentence.forward] at v
  exact guarded ρ _ _ v

end TimeTravelZF.Arithmetic.Certificate.RootCode