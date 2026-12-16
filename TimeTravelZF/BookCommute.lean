import TimeTravelZF.BookReduce

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Encode
open Source.Quote
variable {a b c d : Term n} {f h u v : Program 2}
def unary (j : Nat) (op g : Program 2) {Γ : Ctx} {t : Tree}
    (e : Commutes Δ t Γ)
    (eq : ∀ a g l : Term n, Proof Δ (.eq (lowered (unaryCell j a g l))
      (unaryCell j a g (lowered l)))) :
    Proof Δ (.eq (lowered (val (cellP 1 (fixed j op) g (addr t Γ) (lit 0))))
      (val (cellP 1 (fixed j op) g (addr (Replay.lower t Γ) Γ) (lit 0)))) :=
  transfer (one j (ident op) (ident g) (ident (addr t Γ))) (eq _ _ _)
    (one j (ident op) (ident g) (premise e))

def cutEq (A : F) {Γ : Ctx} {s t : Tree}
    (left : Commutes Δ s (A :: Γ)) (right : Commutes Δ t (A.neg :: Γ)) :
    Commutes Δ (.cut A s t) Γ :=
  transfer (two (ident (form A)) (ident (env Γ)) (ident (addr s (A :: Γ)))
    (ident (addr t (A.neg :: Γ)))) (lowerCut _ _ _ _)
    (two (ident (form A)) (ident (env Γ)) (premise left) (premise right))

set_option maxHeartbeats 1500000 in
/-- The program lowering the original address agrees in PRA with quoting
the logical lowering. No numeral for the complete address is required. -/
def commute (t : Tree) (Γ : Ctx) : Commutes Δ t Γ := by
  cases t
  case keep H l => exact unary 1 (env H) (env Γ) (commute l H) (lowerPass 1 (by decide))
  case cut A l r => exact cutEq A (commute l (A :: Γ)) (commute r (A.neg :: Γ))
  case unpack A B l =>
    exact unary 3 (mk (form A) (form B)) (env Γ) (commute l (A :: B :: Γ)) (lowerPass 3 (by decide))
  case split A B l r => exact split (commute l (A.neg :: Γ)) (commute r (B.neg :: Γ))
  case doubleNeg A l => exact double (commute l (A :: Γ))
  case witness A l =>
    exact unary 6 (form A) (env Γ) (commute l (A :: Γ.map F.lift)) lowerWitness
  case witnessN A l =>
    exact unary 8 (form A) (env Γ) (commute l (A :: Γ.map F.liftN)) lowerWitnessN
  case instanceAt A i l => exact objInst A i (commute l ((A.inst i).neg :: Γ))
  case instanceN A i l => exact numInst A i (commute l ((A.instN i).neg :: Γ))
  all_goals unfold Commutes raw; simp only [Replay.lower,addr]; exact leaf _ _
termination_by structural t
end Encode
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
