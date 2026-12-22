import TimeTravelZF.CertificateSessionMinimumSeedSelectedReduction
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.BodyInduction
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel (fst snd pair)
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b i r m : Term n}
set_option maxHeartbeats 260000
set_option maxRecDepth 6000


def holds (P : Program 2) (z x : Term n) := Formula.eq (.binary P z x) .one

structure Closed (P : Program 2) where
  eq : ∀ {n} {Δ : List (Formula n)} (z x y : Term n),
    Proof Δ (holds P z (cons .zero (Travel.pair x y)))
  mem : ∀ {n} {Δ : List (Formula n)} (z x y : Term n),
    Proof Δ (holds P z (cons .one (Travel.pair x y)))
  neg : ∀ {n} {Δ : List (Formula n)} {z x : Term n},
    Proof Δ (holds P z x) → Proof Δ (holds P z (cons (.numeral 2) x))
  conj : ∀ {n} {Δ : List (Formula n)} {z x y : Term n},
    Proof Δ (holds P z x) → Proof Δ (holds P z y) →
      Proof Δ (holds P z (cons (.numeral 3) (Travel.pair x y)))
  ex : ∀ {n} {Δ : List (Formula n)} {z x : Term n},
    Proof Δ (holds P z x) → Proof Δ (holds P z (cons (.numeral 4) x))

variable {P : Program 2}
def move (e : Proof Δ (.eq x y)) (h : Proof Δ (holds P z y)) :
    Proof Δ (holds P z x) := (mapTwo P (.refl z) e).eqTrans h

variable {d : Nat} {ρ : Fin d → Term n}
def appTag (j : Nat) (f : Program d) (ρ : Fin d → Term n) :
    Proof Δ (.eq (.app (nodeCode.apply₂ (constNat d j) f) ρ) (cons (.numeral j) (.app f ρ))) :=
  binaryComp .nodeCode _ _ ρ (constantAt j ρ) (.refl _)

def appPair (j : Nat) (p q : Program d) (ρ : Fin d → Term n) :
    Proof Δ (.eq (.app (nodeCode.apply₂ (constNat d j) (pairCode.apply₂ p q)) ρ)
      (cons (.numeral j) (Travel.pair (.app p ρ) (.app q ρ)))) :=
  binaryComp .nodeCode _ _ ρ (constantAt j ρ) (binaryComp .pairCode p q ρ (.refl _) (.refl _))

def combine (C : Closed P) {p q : Program d}
    (l : Proof Δ (holds P z (.app p ρ))) (r : Proof Δ (holds P z (.app q ρ))) :
    Proof Δ (holds P z (.app (Schema.conjP p q) ρ)) :=
  move (appPair 3 p q ρ) (C.conj l r)

def existsAt (C : Closed P) {p : Program d} (h : Proof Δ (holds P z (.app p ρ))) :
    Proof Δ (holds P z (.app (Schema.exP p) ρ)) :=
  move (appTag 4 p ρ) (C.ex h)

def fixedApp (C : Closed P) (z : Term n) (ρ : Fin d → Term n) :
    (A : ZF.Formula) → Proof Δ (holds P z (.app (fixedZF d A) ρ))
  | .eq i j => move (appPair 0 (constNat d i) (constNat d j) ρ) (C.eq z _ _)
  | .mem i j => move (appPair 1 (constNat d i) (constNat d j) ρ) (C.mem z _ _)
  | .neg A => move (appTag 2 _ ρ) (C.neg (fixedApp C z ρ A))
  | .conj A B => combine C (fixedApp C z ρ A) (fixedApp C z ρ B)
  | .ex A => existsAt C (fixedApp C z ρ A)

end TimeTravelZF.Arithmetic.Certificate.BodyInduction
