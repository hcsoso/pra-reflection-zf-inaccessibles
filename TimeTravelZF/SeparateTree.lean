import TimeTravelZF.SeparateLeafInsert

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Separate
open Script.Scan ZF.Bisimulation Lowering Witness
open Source.Family (arg lawP atom comparisonP)
open Source.Schema (selectP selectMatrix liftRaw extract single)
open Source.Skeleton (selectRaw)
open Source.Clause (extend renderP)
local notation "C" => Source.Matrix.cons

variable {a b x y d k : Term n} {xs : Fin 2 → Term n}
variable {p u v g h f l : Program 2} {q : Program 3}

open Source.Skeleton (formP context emit)
def extras (extra : Program 3) := Leaf.rules (Witness.append 32 extra)
def scanWith (extra : Program 3) := Witness.checker (extras extra)

def retained (extra : Program 3) {m : Nat} (lo : 0 < m) (hi : m ≤ 32) :
    Includes (Keep.rule m) (scanWith extra) :=
  Clauses.moreRules (Leaf.carry 10 (.second (.second (.second (.second
    (Witness.lookup extra 32 lo hi))))))

def find (xs : Fin 2 → Term n) (i : Nat) (A : F) (Γ : Ctx) (h : A ∈ Γ) :
    Proof Δ (Has xs (context seed i Γ) (formP seed i A)) := by
  match Γ with
  | [] => contradiction
  | B :: Γ =>
    by_cases e : A = B
    · subst B
      exact here xs _ _
    · exact later _ (find xs i A Γ ((List.mem_cons.mp h).resolve_left e))
termination_by structural Γ

def subset (xs : Fin 2 → Term n) (i : Nat) (Γ Λ : Ctx) (h : ∀ A ∈ Λ, A ∈ Γ) :
    Proof Δ (Sub xs (context seed i Γ) Λ.length (context seed i Λ)) := by
  match Λ with
  | [] => exact done xs _
  | A :: Λ =>
    exact add (find xs i A Γ (h _ (List.mem_cons_self ..)))
      (subset xs i Γ Λ (fun B m => h B (List.mem_cons_of_mem _ m)))
termination_by structural Λ

def double (paths : Compare.Paths q)
    (mem : Proof Δ (Has xs g (fixed 8 (fixed 8 u))))
    (prev : Proof Δ (Checked q xs p (C u g))) :
    Proof Δ (Checked q xs (cellP 1 (fixed 5 u) g p (constNat 2 0)) g) := by
  have e := buildCell 1 (fixedEq 5 (Proof.refl (.app u xs))) (Proof.refl (.app g xs))
    (Proof.refl (.app p xs)) (numeralEquation (Δ := Δ) xs 0)
  have yes := memTransport (.refl _) (fixedEq 8 (fixedEq 8 (Proof.refl (.app u xs)))).symmEq mem
  exact transport ((mapOne lowerCode e).eqTrans (lowerNeg _ _ _)) (.refl _)
    (lowerDoubleIntro paths.cuts paths.clashes yes (transport (.refl _) (listEq xs u g).symmEq prev))

/-- Only the actual operations of the fixed raw derivation are needed.
The source check supplies membership. This test records the extra conditions
for using the bounded context programs and the object renamer. -/
def ready : Nat → Ctx → Tree → Bool
  | _, _, .clash _ | _, _, .trans .. | _, _, .edge .. | _, _, .commonRoof .. => true
  | i, _, .insertFailures j b B => decide (i = 1 ∧ j = 1 ∧ b = 0 ∧ B = testCode)
  | i, _, .keep Λ t => decide (0 < Λ.length ∧ Λ.length ≤ 32) && ready i Λ t
  | i, Γ, .cut A t u => ready i (A :: Γ) t && ready i (A.neg :: Γ) u
  | i, Γ, .unpack A B t => ready i (A :: B :: Γ) t
  | i, Γ, .split A B t u => ready i (A.neg :: Γ) t && ready i (B.neg :: Γ) u
  | i, Γ, .doubleNeg A t => ready i (A :: Γ) t
  | i, Γ, .witness A t => Γ.all fragment && ready (i+1) (A :: Γ.map F.lift) t
  | i, Γ, .instanceAt A j t => fragment A && ready i ((A.inst j).neg :: Γ) t
  | _, _, _ => false
termination_by structural _ _ t => t

def initialCtx : Ctx := [(separation 0 Source.Skeleton.dummy).neg]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem readyRaw : ready 0 initialCtx Source.Skeleton.raw.erase = true := by rfl

end TreeScan.Separate

end TimeTravelZF.Aux.Replay.Numeric.Internal
