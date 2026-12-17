import TimeTravelZF.TripAgreementWidthBinders

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan

namespace Compiler
open Source.Quote Library.Encode Lowering

def closedOpcode (k j : Nat) (p γ l r : Program 2) (d : Term n)
    (h1 : j ≠ 1) (h2 : j ≠ 2) (h3 : j ≠ 3) (h6 : j ≠ 6) (h7 : j ≠ 7) :
    Proof Δ (valid (val (cellP k (fixed j p) γ l r)) d) :=
  change (Library.Encode.cell k (Library.Encode.tag j (ident p)) (ident γ)
    (ident l) (ident r)).symmEq (.refl _) (terminal _ _ _ _ _ _ h1 h2 h3 h6 h7)

set_option maxHeartbeats 1800000 in
/-- Only instructions entered by ordinary replay need recursive width
proofs. Quoted numerical instructions use the catalogue on entry. -/
def book {d : Term n} {o m : Nat} (t : Tree) (Γ : Ctx) (ok : t.check o m Γ = true)
    (bound : Proof Δ (Internal.lower d (.numeral o))) :
    Proof Δ (valid (Library.Encode.raw t Γ) d) := by
  cases t
  case keep H l =>
    simp only [Tree.check,Bool.and_eq_true] at ok
    exact change (Library.Encode.one 1 (ident (env H)) (ident (env Γ))
      (ident (addr l H))).symmEq (.refl _) (keep (book l H ok.2 bound))
  case cut A l r =>
    simp only [Tree.check,Bool.and_eq_true] at ok
    exact change (two (ident (form A)) (ident (env Γ)) (ident (addr l (A :: Γ)))
      (ident (addr r (A.neg :: Γ)))).symmEq (.refl _)
      (cut (quotedForm A (of_decide_eq_true ok.1.1).1 bound)
        (book l _ ok.1.2 bound) (book r _ ok.2 bound))
  case unpack A B l =>
    simp only [Tree.check,Bool.and_eq_true] at ok
    exact change (Library.Encode.one 3 (ident (mk (form A) (form B))) (ident (env Γ))
      (ident (addr l (A :: B :: Γ)))).symmEq (.refl _) (unpack (book l _ ok.2 bound))
  case witness A l =>
    simp only [Tree.check,Bool.and_eq_true] at ok
    exact change (Library.Encode.one 6 (ident (form A)) (ident (env Γ))
      (ident (addr l (A :: Γ.map F.lift)))).symmEq (.refl _) (witness (book l _ ok.2 (incBound bound)))
  case instanceAt A i l =>
    simp only [Tree.check,Bool.and_eq_true] at ok
    have lt := extendBound bound (Raise.numeralLe (i+1) o (of_decide_eq_true ok.1.1))
    have eq := Library.Encode.join (ident (Δ := Δ) (form A)) (numeralEquation Library.Encode.args i)
    exact change (Library.Encode.one 7 eq (ident (env Γ))
      (ident (addr l ((A.inst i).neg :: Γ)))).symmEq (.refl _)
      (instanceAt (replaceBound (.refl _) (mapOne .succ (pairFields.right _ _).symmEq) lt))
  all_goals
    simp only [Library.Encode.raw,addr,op]
    exact closedOpcode _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
termination_by structural t

def loweredBook {o m : Nat} (t : Tree) (Γ : Ctx) (ok : t.check o m Γ = true)
    (scope : Scoped o m Γ) (bound : Proof Δ (Internal.lower d (.numeral o))) :
    Proof Δ (valid (lowered (Library.Encode.raw t Γ)) d) :=
  change (commute t Γ).symmEq (.refl _) (book _ Γ (Replay.lower_checked ok scope) bound)

def closedBook {A : F} (c : Source.Closed A) (fit : F.Fits 0 0 A) (d : Term n) :
    Proof Δ (valid (lowered (ClosedUse.raw c)) d) := by
  refine loweredBook c.proof [A] c.valid ?_ (fitOfGap (zeroAdd d))
  intro B mem
  rw [List.mem_singleton.mp mem]
  exact fit

end Compiler
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
