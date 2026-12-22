import TimeTravelZF.CertificateSessionMinimumSeedPhysicalAnswer
import TimeTravelZF.BoundaryTISpecializeWidth
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FieldWidth
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Script.Scan TreeScan Lowering
open TreeScan.Travel.Agreement.ObjectWalk (DiagonalRead.accepts)
open Template (Row pairMove)
open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (direct directValid)
variable {n : Nat} {Δ : List (Formula n)} {a b c e x y u v d r s t f g w m : Term n}
set_option maxHeartbeats 1100000

open TreeScan.Travel.Agreement.ObjectWalk

def safe (r d a : Term n) :=
  let l := DiagonalRead.ones d
  Formula.imp (Internal.lower r a) (TreeScan.Travel.Agreement.ObjectWalk.check a r a r (world r Joint.probe l l))

def atom (j : Nat) (lo : 5 < j) (hi : j < 8) (r d a : Term n) :
    Proof Δ (safe r d (tagTerm j a)) :=
  .impIntro (makeNumberAtom j lo hi _ _ _ _ _)

def both (h : Proof Δ (safe r d a)) (p : Proof Δ (safe r d b)) :
    Proof Δ (safe r d (joinCode 9 a b)) := by
  let G := Internal.lower r (joinCode 9 a b)
  have l : Proof (G :: Δ) G := .logical (.premise .zero)
  exact .impIntro (makeBoth l l ((PRA.under G h).impElim (withinPrev (extendBound l (leftSmaller _ _ _))))
    ((PRA.under G p).impElim (withinPrev (extendBound l (rightSmaller _ _ _)))))

def negative (h : Proof Δ (safe r d a)) :
    Proof Δ (safe r d (tagTerm 8 a)) := by
  let G := Internal.lower r (tagTerm 8 a)
  have l : Proof (G :: Δ) G := .logical (.premise .zero)
  exact .impIntro (makeNeg l l ((PRA.under G h).impElim (withinPrev (extendBound l (bodySmaller _ _)))))

def binder (h : Proof Δ (safe r d a)) :
    Proof Δ (safe r d (tagTerm 11 a)) := by
  let G := Internal.lower r (tagTerm 11 a)
  have l : Proof (G :: Δ) G := .logical (.premise .zero)
  exact .impIntro (makeNumber l l ((PRA.under G h).impElim (withinPrev (extendBound l (bodySmaller _ _)))))

def conclude (h : Proof Δ (safe a d a)) : Proof Δ (DiagonalRead.accepts d a) :=
  DiagonalRead.write (h.impElim (withinSelf a))

def args (r d a : Term n) : Fin 3 → Term n := Fin.cases r (slots d a)
def tested (r d a : Term n) := Pattern.form (direct (args r d a)) (safe (.var 0) (.var 1) (.var 2))

def move (h : Proof Δ (.eq a b)) (r d : Term n) :
    Proof Δ (.eq (tested r d a) (tested r d b)) := by
  have e : ∀ i, Proof Δ (.eq (args r d a i) (args r d b i)) :=
    Fin.cases (.refl _) (Fin.cases (.refl _) (Fin.cases h (fun j => Fin.elim0 j)))
  exact FormLink.moveQF (A := safe (.var 0) (.var 1) (.var 2)) (.imp (.eq _ _) (.eq _ _)) e

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FieldWidth
