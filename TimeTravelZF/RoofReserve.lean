import TimeTravelZF.RoofFields

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Birth
open Script.Scan Grid
variable {s N g h x y t a b c d i j r u v : Term n}

def freshFlag (N s : Term n) : Proof Δ (.eq (fst (fresh N s)) .one) :=
  (Proof.eqTrans (pairFields.left _ _) (zeroBranch _ _))

def freshTime (N s : Term n) : Proof Δ (.eq (stamp (fresh N s)) (size (fst s))) :=
  (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)

def freshData (N s : Term n) :
    Proof Δ (.eq (snd (snd (fresh N s))) (pair N (indices (count s)))) :=
  (mapOne .rightCode (pairFields.right _ _)).eqTrans (pairFields.right _ _)

def freshCredit (N s : Term n) : Proof Δ (.eq (credit (fresh N s)) N) :=
  (mapOne .leftCode (freshData N s)).eqTrans (pairFields.left _ _)

def freshHist (N s : Term n) : Proof Δ (.eq (history (fresh N s)) (indices (count s))) :=
  (mapOne .rightCode (freshData N s)).eqTrans (pairFields.right _ _)

def two (N s : Term n) := roof N (roof N s)
def mark (N s : Term n) := fresh N (roof N s)

def ordered (N s : Term n) : Marker Δ (count s) (count s) (fresh N s) (mark N s) := by
  have e := freshHist (Δ := Δ) N s
  have start := (freshHist (Δ := Δ) N (roof N s)).eqTrans
    (mapOne Lists.indices (countNext _ _ _))
  exact ⟨freshFlag _ _,freshFlag _ _,(mapOne Lists.size e).eqTrans (rangeSize _),
    start.eqTrans ((rangeNext _).eqTrans (mapTwo Batch.extend (.refl _) e.symmEq))⟩

def located (N s : Term n) :
    Located Δ (two N s) (count s) (.unary .succ (count s)) (count s) (fresh N s) (mark N s) :=
  ⟨oldSlot N .zero (newSlot N s .zero),
    (mapTwo Lists.lookup (.refl _) (countNext N s .zero).symmEq).eqTrans (newSlot N (roof N s) .zero),
    ordered N s⟩

def reserve (N s : Term n) :
    Reserve Δ N (two N s) (count s) (.unary .succ (count s)) (count s)
      (fresh N s) (mark N s) (snd (roof N s)) (fresh N s) N := by
  have pageAt := (mapTwo Lists.lookup (archive (Δ := Δ) N (roof N s) .zero)
    (freshTime N (roof N s))).eqTrans (last _ _)
  exact ⟨located N s,pageAt,newSlot N s .zero,freshCredit N s,
    replaceBound (freshCredit N s).symmEq (.refl _) (withinSelf N)⟩

def retain {past pivot : Term n}
    (h : Reserve Δ N s y t i b c past pivot r) (base : Term n) :
    Reserve Δ N (born N s base) y t i b c past pivot r :=
  ⟨⟨oldSlot N base h.live.key,oldSlot N base h.live.mark,h.live.shape⟩,
    (mapTwo Lists.lookup (archive _ _ _) (.refl _)).eqTrans (keep _ h.page),
    h.origin,h.full,h.creditBound⟩

end TreeScan.Travel.Birth

end TimeTravelZF.Aux.Replay.Numeric.Internal
