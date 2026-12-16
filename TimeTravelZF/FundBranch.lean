import TimeTravelZF.FundReserve

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Funding
open Script.Scan Anchor Lowering Exit Reindex Placement
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

structure Funds (Δ : List (Formula n)) (N s x : Term n) where
  localBound : Proof Δ (Internal.lower (Birth.amount s) (cost x))
  globalBound : Proof Δ (Internal.lower N (demand x))

def seed (test : Program 4) (p : Term n) :
    let N := (source test).budget p
    Funds Δ N (initial N) (Reindex.root p) := by
  let N := (source test).budget p
  have e := budgetEq (Δ := Δ) test p
  have b := maxBounds (Δ := Δ) (cost (Reindex.root p)) (demand (Reindex.root p))
  exact ⟨replaceBound ((seedAmount N).eqTrans e).symmEq (.refl _) (.conjLeft b),
    replaceBound e.symmEq (.refl _) (.conjRight b)⟩

def unary (old : Funds Δ N s (Stock.cellTerm .one u ctx l .zero))
    (next : Proof Δ (Internal.lower (Birth.amount t) (.unary .pred (Birth.amount s)))) :
    Funds Δ N t l := by
  have h := pay old.localBound (oneDepth _ _ _) (withinSelf (depth l))
  exact ⟨extendBound next (Birth.predLower (release h)),
    replaceBound (.refl _) (oneDemand _ _ _) old.globalBound⟩

structure CutFunds (Δ : List (Formula n)) (N s f l r : Term n) where
  grade : Proof Δ (Internal.lower N (required f))
  left : Funds Δ N s l
  right : Funds Δ N s r

def cut (old : Funds Δ N s (cutCell f ctx l r))
    (next : Proof Δ (Internal.lower (Birth.amount t) (.unary .pred (Birth.amount s)))) :
    CutFunds Δ N t f l r := by
  have h := replaceBound (.refl _) (cutDemand _ _ _ _) old.globalBound
  have b := maxBounds (Δ := Δ) (required f) (larger (demand l) (demand r))
  have g := extendBound h (.conjRight b)
  have d := maxBounds (Δ := Δ) (depth l) (depth r)
  have a := maxBounds (Δ := Δ) (demand l) (demand r)
  have eq := binaryDepth (Δ := Δ) 1 (tagTerm 2 f) ctx l r
  have left := pay (l := l) old.localBound eq (.conjLeft d)
  have right := pay (l := r) old.localBound eq (.conjRight d)
  exact ⟨extendBound h (.conjLeft b),
    ⟨extendBound next (Birth.predLower (release left)),extendBound g (.conjLeft a)⟩,
    ⟨extendBound next (Birth.predLower (release right)),extendBound g (.conjRight a)⟩⟩

def afterBirth (N g k : Term n) (h : Proof Δ (room s)) :
    Proof Δ (Internal.lower (Birth.amount (Birth.output N s (index s g) k))
      (.unary .pred (Birth.amount s))) := by
  have e := Birth.decrement N (index s g) k (Birth.notLast h)
  exact replaceBound ((fstMap e).eqTrans (pairFields.left _ _)).symmEq (.refl _) (withinSelf _)

def afterReturn (N g a d v j z t : Term n) (h : Proof Δ (room s)) :
    Proof Δ (Internal.lower (Birth.amount (result t a d (Exit.page N s g) v j z))
      (.unary .pred (Birth.amount s))) := by
  have e := (restoredControls (Δ := Δ) t a d (Exit.page N s g) v j z).eqTrans (cutPage N g h)
  exact replaceBound ((fstMap e).eqTrans (pairFields.left _ _)).symmEq (.refl _) (withinSelf _)

end TreeScan.Travel.Funding

end TimeTravelZF.Aux.Replay.Numeric.Internal
