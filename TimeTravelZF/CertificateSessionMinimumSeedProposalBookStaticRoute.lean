import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentBooks
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterGuard
import TimeTravelZF.CertificateGround
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent
open Program PRLogic PRA Scan Assembly Stopping
open Aux Aux.Replay Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan
open Inaccessible.Induction.Transfer
open Library (Site Reach)
open Library.Encode (val code)
variable {n : Nat} {Δ : List (Formula n)} {P : Program 2}
set_option maxRecDepth 7500
set_option maxHeartbeats 650000
set_option pp.maxSteps 140
attribute [local irreducible] Arithmetic.Certificate.program
namespace Static

open Source.Quote (lit mk form op contextP)
open Lowering (cellP fixed)
open Library.Encode (raw ident)
variable {t : Tree} {Γ : Ctx} {a b i j : Nat} {z : Term n} {f g l r : Program 2}

def single (k : j = 1 ∨ j = 3 ∨ j = 6 ∨ j = 8)
    (top : Proof Δ (ChoiceCode.holds P z (val (cellP i (fixed j f) g l r))))
    (left : Proof Δ (Route.holds P z (val l))) :
    Proof Δ (Route.holds P z (val (cellP i (fixed j f) g l r))) := by
  have eq := Library.Encode.cell (Δ := Δ) i (Library.Encode.tag j (ident f))
    (ident g) (ident l) (ident r)
  exact (mapTwo (Route.test P) (.refl _) eq).eqTrans
    (Route.unary P k ((mapTwo P (.refl _) eq.symmEq).eqTrans top) left)

def both (top : Proof Δ (ChoiceCode.holds P z (val (cellP i (fixed 2 f) g l r))))
    (left : Proof Δ (Route.holds P z (val l))) (right : Proof Δ (Route.holds P z (val r))) :
    Proof Δ (Route.holds P z (val (cellP i (fixed 2 f) g l r))) := by
  have eq := Library.Encode.cell (Δ := Δ) i (Library.Encode.tag 2 (ident f))
    (ident g) (ident l) (ident r)
  exact (mapTwo (Route.test P) (.refl _) eq).eqTrans
    (Route.binary P ((mapTwo P (.refl _) eq.symmEq).eqTrans top) left right)

def tip (k : j ≠ 2 ∧ j ≠ 1 ∧ j ≠ 3 ∧ j ≠ 6 ∧ j ≠ 8)
    (top : Proof Δ (ChoiceCode.holds P z (val (cellP i (fixed j f) g l r)))) :
    Proof Δ (Route.holds P z (val (cellP i (fixed j f) g l r))) := by
  have eq := Library.Encode.cell (Δ := Δ) i (Library.Encode.tag j (ident f))
    (ident g) (ident l) (ident r)
  exact (mapTwo (Route.test P) (.refl _) eq).eqTrans
    (Route.leaf P k ((mapTwo P (.refl _) eq.symmEq).eqTrans top))

/-- The path scanner descends only for keep, cut, unpack, and the two
witness instructions. The other tags require a single local check. -/
def route (t : Tree) (a b : Nat) (Γ : Ctx)
    (ok : ∀ {p : List Bool} {s : Library.Site}, Reach ⟨t,a,b,Γ⟩ p s → Proof Δ (ChoiceCode.holds P z (code s))) :
    Proof Δ (Route.holds P z (raw t Γ)) := by
  match t with
  | .keep H u =>
    exact single (j := 1) (by decide) (ok .here) (route u a b H fun path => ok (.keep path))
  | .cut A u v =>
    exact both (ok .here) (route u a b (A :: Γ) fun path => ok (.left path))
      (route v a b (A.neg :: Γ) fun path => ok (.right path))
  | .unpack A B u =>
    exact single (j := 3) (by decide) (ok .here) (route u a b (A :: B :: Γ) fun path => ok (.unpack path))
  | .witness A u =>
    exact single (j := 6) (by decide) (ok .here)
      (route u (a+1) b (A :: Γ.map F.lift) fun path => ok (.obj path))
  | .witnessN A u =>
    exact single (j := 8) (by decide) (ok .here)
      (route u a (b+1) (A :: Γ.map F.liftN) fun path => ok (.num path))
  | .clash _ => exact tip (j := 0) (by decide) (ok .here)
  | .split _ _ _ _ => exact tip (j := 4) (by decide) (ok .here)
  | .doubleNeg _ _ => exact tip (j := 5) (by decide) (ok .here)
  | .instanceAt _ _ _ => exact tip (j := 7) (by decide) (ok .here)
  | .instanceN _ _ _ => exact tip (j := 9) (by decide) (ok .here)
  | .trans _ _ _ => exact tip (j := 10) (by decide) (ok .here)
  | .edge _ _ => exact tip (j := 11) (by decide) (ok .here)
  | .cover _ _ => exact tip (j := 12) (by decide) (ok .here)
  | .eqMember _ _ _ => exact tip (j := 13) (by decide) (ok .here)
  | .refl _ => exact tip (j := 14) (by decide) (ok .here)
  | .eqContainer _ _ _ => exact tip (j := 15) (by decide) (ok .here)
  | .eqCoord _ _ _ => exact tip (j := 16) (by decide) (ok .here)
  | .commonRoof _ _ => exact tip (j := 17) (by decide) (ok .here)
  | .insertFailures _ _ _ => exact tip (j := 18) (by decide) (ok .here)
  | .collection _ _ => exact tip (j := 19) (by decide) (ok .here)
  | .regular _ _ => exact tip (j := 20) (by decide) (ok .here)
  | .bankExists => exact tip (j := 21) (by decide) (ok .here)
  | .bankMember _ _ => exact tip (j := 22) (by decide) (ok .here)
  | .bankSupply _ _ => exact tip (j := 23) (by decide) (ok .here)
  | .rowDown _ _ _ => exact tip (j := 24) (by decide) (ok .here)
  | .rowUp _ _ _ => exact tip (j := 25) (by decide) (ok .here)
  | .least _ _ => exact tip (j := 26) (by decide) (ok .here)
  | .calculate _ _ _ => exact tip (j := 27) (by decide) (ok .here)
  | .nonzero _ _ => exact tip (j := 28) (by decide) (ok .here)
  | .rowEq _ _ _ _ => exact tip (j := 29) (by decide) (ok .here)
  | .predCases _ => exact tip (j := 30) (by decide) (ok .here)
  | .makeGap _ _ => exact tip (j := 31) (by decide) (ok .here)
  | .readGap _ _ => exact tip (j := 32) (by decide) (ok .here)
termination_by structural t

end Static
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent
