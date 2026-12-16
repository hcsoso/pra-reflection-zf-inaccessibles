import TimeTravelZF.TripAgreementFusionFold

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Fusion
open Library Library.Partial Lowering
open Inputs
open Inputs.Archive.Links.Cert.Vault.Dynamic (Across two)
variable {ys zs : Fin 3 → Term n} {P Q : Program 3}

def yes (e : Proof Δ (.eq x .zero)) (a b : Term n) :
    Proof Δ (.eq (.ternary .ifZero x a b) a) :=
  (mapThree .ifZero e (.refl a) (.refl b)).eqTrans (zeroBranch _ _)
def no (e : Proof Δ (nonzeroTerm x)) (a b : Term n) :
    Proof Δ (.eq (.ternary .ifZero x a b) b) :=
  (mapThree .ifZero (.impElim (zeroCases _) e) (.refl a) (.refl b)).eqTrans (succBranch _ _ _)

abbrev Rel (Δ : List (Formula n)) (r : Term n) (ys zs : Fin 3 → Term n) (P : Program 3) :=
  Proof Δ (.eq (fillAt r (.app P ys)) (.app P zs))

def incRel (e : Rel Δ r ys zs P) : Rel Δ r ys zs (incP P) := by
  let a := Term.app P ys
  have out := incOut (P := P) (ys := ys) (Δ := Δ) (.refl a)
  refine casesOf (P := .eq (hd a) .zero) (Q := nonzeroTerm (hd a))
    (.impIntro (.logical (.premise .zero))) ?_ ?_
  · have lit := (PRA.under _ e).symmEq.eqTrans (literal r (a := a) assumeEq)
    have eq := (PRA.under _ out).eqTrans (yes assumeEq _ _)
    exact (mapTwo fillCode eq (.refl _)).eqTrans
      ((keep _ _).eqTrans (Partial.incEq (t := .lit (tl a)) lit).symmEq)
  · have eq := (PRA.under (nonzeroTerm (hd a)) out).eqTrans (no (.logical (.premise .zero)) _ _)
    exact (mapTwo fillCode eq (.refl _)).eqTrans
      ((incNode (PRA.under _ e)).eqTrans (incOut (ys := zs) (P := P) (.refl _)).symmEq)

def symbolic (mul : Bool) (e : Rel Δ r ys zs P) (h : Rel Δ r ys zs Q)
    (eq : Proof Δ (.eq (.app (combineP mul P Q) ys)
      (joinCode (Partial.key mul) (.app P ys) (.app Q ys)))) :
    Rel Δ r ys zs (combineP mul P Q) :=
  (mapTwo fillCode eq (.refl _)).eqTrans ((binNode mul e h).eqTrans
    (binOut mul (ys := zs) (P := P) (Q := Q) (.refl _) (.refl _)).symmEq)

def binRel (mul : Bool) (e : Rel Δ r ys zs P) (h : Rel Δ r ys zs Q) :
    Rel Δ r ys zs (combineP mul P Q) := by
  let a := Term.app P ys
  let b := Term.app Q ys
  have out := binOut mul (P := P) (Q := Q) (ys := ys) (Δ := Δ) (.refl a) (.refl b)
  refine casesOf (P := .eq (hd a) .zero) (Q := nonzeroTerm (hd a))
    (.impIntro (.logical (.premise .zero))) ?_ ?_
  · have lit := (PRA.under _ e).symmEq.eqTrans (literal r (a := a) assumeEq)
    have eq := (PRA.under _ out).eqTrans (yes assumeEq _ _)
    refine casesOf (P := .eq (hd b) .zero) (Q := nonzeroTerm (hd b))
      (.impIntro (.logical (.premise .zero))) ?_ ?_
    · have litB := (PRA.under _ (PRA.under (.eq (hd a) .zero) h)).symmEq.eqTrans (literal r (a := b) assumeEq)
      have full := (PRA.under _ eq).eqTrans (yes assumeEq _ _)
      exact (mapTwo fillCode full (.refl _)).eqTrans ((keep _ _).eqTrans
        (combineEq (t := .lit (tl a)) (u := .lit (tl b)) mul (PRA.under _ lit) litB).symmEq)
    · exact symbolic mul (PRA.under _ (PRA.under _ e)) (PRA.under _ (PRA.under _ h))
        ((PRA.under _ eq).eqTrans (no (.logical (.premise .zero)) _ _))
  · exact symbolic mul (PRA.under _ e) (PRA.under _ h)
      ((PRA.under _ out).eqTrans (no (.logical (.premise .zero)) _ _))
end Fusion

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
