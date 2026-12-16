import TimeTravelZF.DenyRecord

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Denials
open Script.Scan Anchor Lowering Exit Reindex Placement Funding
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

variable {key other : Term n}

def throughPairLeft (r : Term n) (h : Proof Δ (Internal.lower (rank l) (required f))) :
    Proof Δ (Internal.lower (rank (tagTerm 9 (pair l r))) (required f)) :=
  replaceBound (pairRank l r).symmEq (.refl _)
    (extendBound (.conjLeft (maxBounds _ _)) h)

def throughPairRight (l : Term n) (h : Proof Δ (Internal.lower (rank r) (required f))) :
    Proof Δ (Internal.lower (rank (tagTerm 9 (pair l r))) (required f)) :=
  replaceBound (pairRank l r).symmEq (.refl _)
    (extendBound (.conjRight (maxBounds _ _)) h)

def throughBinder (j : Nat) (h : Proof Δ (Internal.lower (rank x) (required f))) :
    Proof Δ (Internal.lower (rank (tagTerm (10+j) x)) (required f)) :=
  replaceBound (binderRank j x).symmEq (.refl _) h

def direct (f : Term n) : Proof Δ (Internal.lower (rank (neg f)) (required f)) :=
  replaceBound (negRank f).symmEq (.refl _) (withinSelf _)

/-- A denial carried inside the incoming argument uses the live key credit
of the caller. The saved dependencies on the other side use recover. -/
def transfer (h : Proof Δ (usable N p s y t i b c past pivot pc f l))
    (call : Proof Δ (usable N p s x z j a d u v key other r))
    (sub : Proof Δ (Internal.lower (rank other) (required f))) :
    Proof Δ (usable N p (result s a d u v j z) (plus (width u) y) (plus (width u) t) i
      (copy b (width u) (cap a)) (copy c (width u) (cap a)) past pivot pc f l) := by
  have caller := unpack (Proof.conjLeft (Proof.conjRight call))
  exact .conjIntro (.conjLeft h) (carry _ _ _ _ _ (.conjLeft (.conjRight h))
    (extendBound caller.creditBound (incBound sub)))

def send (frame deps : Term n) (call : Proof Δ (usable N p s x z j a d u v key other r)) :
    Proof Δ (.eq (.binary sendCode (denial y t frame deps) (.unary .succ j))
      (denial (plus (width u) y) (plus (width u) t) frame deps)) :=
  (mapTwo sendCode (.refl _) (Proof.conjLeft (Proof.conjLeft call)).symmEq).eqTrans
    (Env.sendSaved _ _ _ _ _)

end TreeScan.Travel.Denials

end TimeTravelZF.Aux.Replay.Numeric.Internal
