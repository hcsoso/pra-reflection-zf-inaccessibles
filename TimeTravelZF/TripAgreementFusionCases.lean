import TimeTravelZF.TripAgreementFusionCombine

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

def branch {A B : Program 3} (k : Nat) (eq : Across Δ ys zs P)
    (hit : Rel Δ r ys zs A) (miss : Rel Δ r ys zs B) :
    Rel Δ r ys zs (ifLt P (constNat 3 k) A B) := by
  let diff := Program.sub.apply₂ (constNat 3 k) P
  let z := Term.app diff zs
  have same := two .sub ((numeralEquation (Δ := Δ) ys k).eqTrans (numeralEquation zs k).symmEq) eq
  refine casesOf (P := .eq z .zero) (Q := .eq z (.unary .succ (.unary .pred z))) (zeroCases z) ?_ ?_
  · have l := takeZero diff B A ys ((PRA.under _ same).eqTrans assumeEq) (.refl _)
    exact (mapTwo fillCode l (.refl _)).eqTrans ((PRA.under _ miss).eqTrans
      (takeZero diff B A zs assumeEq (.refl _)).symmEq)
  · have l := takeSucc diff B A ys (i := .unary .pred z) ((PRA.under _ same).eqTrans assumeEq) (.refl _)
    exact (mapTwo fillCode l (.refl _)).eqTrans ((PRA.under _ hit).eqTrans
      (takeSucc diff B A zs assumeEq (.refl _)).symmEq)

def src (d w : Term n) := pair (.unary .succ d) w
def dst (d w x : Term n) := pair d (push x w)
def env (f r : Term n) := Partial.inputs protectSlot zeroSlot f r

def low (f d w x : Term n) :
    Rel Δ (pair d x) (env f (src d w)) (env f (dst d w x))
      (protectSlot.apply₂ (bodyP (.proj 0)) (.proj 2)) := by
  have e (r : Term n) := binaryComp protectSlot _ (.proj 2) (env f r)
    (moreEq (Partial.first (Δ := Δ) protectSlot zeroSlot f r))
    (show Proof Δ (.eq (.app (.proj 2) (env f r)) r) from .equation (.proj 2 _))
  exact (mapTwo fillCode (e _) (.refl _)).eqTrans ((slot _ _ _ _).eqTrans (e _).symmEq)

def high (ys zs : Fin 3 → Term n) (r : Term n) :
    Rel Δ r ys zs (zeroSlot.apply₂ (bodyP (.proj 0)) (.proj 2)) := by
  have e (ts : Fin 3 → Term n) :
      Proof Δ (.eq (.app (zeroSlot.apply₂ (bodyP (.proj 0)) (.proj 2)) ts) (tagTerm 0 .zero)) := by
    let vs : Fin 2 → Term n := Fin.cases (.app (bodyP (.proj 0)) ts)
      (Fin.cases (.app (.proj 2) ts) Fin.elim0)
    exact (binaryComp zeroSlot _ _ ts (.refl _) (.refl _)).eqTrans
      (fixedEq 0 (.equation (.zero vs)))
  exact (mapTwo fillCode (e ys) (.refl _)).eqTrans ((keep _ _).eqTrans (e zs).symmEq)

def claim (f d w x : Term n) :=
  Formula.eq (fillAt (pair d x) (closeAt (.unary .succ d) w f)) (closeAt d (push x w) f)

def finish (ok : Rel Δ (pair d x) (env f (src d w)) (env f (dst d w x))
    (Partial.step protectSlot zeroSlot)) : Proof Δ (claim f d w x) :=
  (mapTwo fillCode (courseEquation (Partial.step protectSlot zeroSlot) f (src d w)) (.refl _)).eqTrans
    (ok.eqTrans (courseEquation (Partial.step protectSlot zeroSlot) f (dst d w x)).symmEq)

def empty (d w x : Term n) : Proof Δ (claim .zero d w x) := by
  have tag (r : Term n) := (firstEq (Partial.first (Δ := Δ) protectSlot zeroSlot .zero r)).eqTrans
    ((mapOne .leftCode predZero).eqTrans leftZero)
  refine finish ?_
  unfold Partial.step
  exact (mapTwo fillCode (takeLt 0 _ (tag _) (.refl _)) (.refl _)).eqTrans
    ((low _ _ _ _).eqTrans (takeLt 0 _ (tag _) (.refl _)).symmEq)
end Fusion

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
