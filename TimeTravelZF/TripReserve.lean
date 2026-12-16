import TimeTravelZF.TripPaste

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel
open Script.Scan Arithmetic.Program.Batch
variable {s N x z y t j a b c d u v w : Term n}
variable {xs : Fin 3 → Term n} {p q r : Program 3}

variable {i r k past pivot : Term n}

def clipBound (old : Proof Δ (Internal.lower b r)) (room : Proof Δ (Internal.lower c r)) :
    Proof Δ (Internal.lower (clipped b c) r) := by
  let test := Term.binary .sub c b
  refine casesOf (P := .eq test .zero) (Q := .eq test (.unary .succ (.unary .pred test)))
    (zeroCases test) ?_ ?_
  · have e : Proof (.eq test .zero :: Δ) (.eq test .zero) := assumeEq
    exact replaceBound ((mapThree .ifZero e (.refl c) (.refl b)).eqTrans
      (zeroBranch _ _)).symmEq (.refl _) (PRA.under _ room)
  · have e : Proof (.eq test (.unary .succ (.unary .pred test)) :: Δ)
        (.eq test (.unary .succ (.unary .pred test))) := assumeEq
    exact replaceBound ((mapThree .ifZero e (.refl c) (.refl b)).eqTrans
      (succBranch _ _ _)).symmEq (.refl _) (PRA.under _ old)

def capBound (h : Proof Δ (Internal.lower (credit a) (.unary .succ r))) :
    Proof Δ (Internal.lower (cap a) r) :=
  fitOfGap (((predSucc _).symmEq.eqTrans (mapOne .pred (succAdd _ _).symmEq)).eqTrans
    (mapOne .pred h))

/-- The archived pivot and both live histories refer to the original
index i. The live endpoints y and t may have moved repeatedly. -/
structure Reserve (Δ : List (Formula n)) (N s y t i b c past pivot r : Term n) where
  live : Located Δ s y t i b c
  page : Proof Δ (slot (fst s) (stamp c) past)
  origin : Proof Δ (slot (fst past) i pivot)
  full : Proof Δ (.eq (credit pivot) N)
  creditBound : Proof Δ (Internal.lower (credit b) r)

def Reserve.carry (h : Reserve Δ N s y t i b c past pivot r) (d u v j z : Term n)
    (room : Proof Δ (Internal.lower (credit a) (.unary .succ r))) :
    Reserve Δ N (result s a d u v j z) (plus (width u) y) (plus (width u) t) i
      (copy b (width u) (cap a)) (copy c (width u) (cap a)) past pivot r := by
  have key := carried (Δ := Δ) b (width u) (cap a)
  have mark := carried (Δ := Δ) c (width u) (cap a)
  have page : Proof Δ (slot (fst (result s a d u v j z)) (stamp (copy c (width u) (cap a))) past) :=
    (mapTwo Lists.lookup (pairFields.left _ _) mark.time).eqTrans h.page
  exact ⟨h.live.carry a d u v j z,page,h.origin,h.full,
    replaceBound key.amount.symmEq (.refl _) (clipBound h.creditBound (capBound room))⟩

def Reserve.ready (h : Reserve Δ N s y t i b c past pivot r)
    (positive : Proof Δ (Internal.lower r .one)) (refl : Proof Δ (same s y y)) :
    Return Δ N s y t i b c past pivot y :=
  h.live.shape.ready h.live.key h.live.mark h.page h.origin
    (positiveOf (extendBound h.creditBound positive)) h.full refl

def Reserve.afterTrip (h : Reserve Δ N s y t i b c past pivot r)
    (room : Proof Δ (Internal.lower (credit a) (.unary .succ r)))
    (positive : Proof Δ (Internal.lower r .one))
    (refl : Proof Δ (same (result s a d u v j z) (plus (width u) y) (plus (width u) y)))
    (frame deps arg : Term n) :
    Proof Δ (.conj
      (.eq (runCall N (result s a d u v j z)
        (.binary sendCode (denial y t frame deps) (width u)) arg)
        (.unary .succ (result (result s a d u v j z) (copy b (width u) (cap a))
          (copy c (width u) (cap a)) past pivot i (plus (width u) t))))
      (.eq (snd (call (result s a d u v j z)
        (.binary sendCode (denial y t frame deps) (width u)) arg))
        (restored frame deps arg i))) :=
  ((h.carry d u v j z room).ready positive refl).shifted frame deps arg

end TreeScan.Travel

end TimeTravelZF.Aux.Replay.Numeric.Internal
