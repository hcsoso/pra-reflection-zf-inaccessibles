import TimeTravelZF.FundBranch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Funding
open Script.Scan Anchor Lowering Exit Reindex Placement
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

structure Ready (Δ : List (Formula n)) (test : Program 4) (p i g s x pc w xs : Term n) where
  site : AtTree Δ test p i g s x pc w xs
  funds : Funds Δ ((source test).budget p) s x

variable {test : Program 4}

def beginRun (test : Program 4) (p : Term n) :
    let N := (source test).budget p
    Ready Δ test p .zero .zero (initial N) (Reindex.root p) .zero Reindex.emptyFrame .zero :=
  ⟨Placement.root test p,seed test p⟩

def Ready.keep (old : Ready Δ test p i g s (unaryCell 1 h ctx l) pc w xs) :
    let N := (source test).budget p
    Ready Δ test p (.unary .succ i) (moveList g s) (board N g s)
      l pc w (Reindex.subset ctx h xs) := by
  have room := enough old.funds.localBound
  exact ⟨old.site.keep room,unary (u := tagTerm 1 h) (ctx := ctx) old.funds
    (afterBirth _ g .one room)⟩

def Ready.right (old : Ready Δ test p i g s (cutCell f ctx l r) pc w xs) :
    let N := (source test).budget p
    Ready Δ test p (.unary .succ i) (Exit.moves s g) (dst N s g)
      r (.binary skipLeft pc l) w (saved N s g (Exit.branch pc w) xs) := by
  let N := (source test).budget p
  have room := enough old.funds.localBound
  exact ⟨Placement.right old.site room,
    (cut old.funds (afterBirth N g (.numeral 2) room)).right⟩

/-- Retain just the page, the address and their numerical bounds.
The caller may paste the page on a different board. -/
structure Saved (Δ : List (Formula n)) (N p u pc f l : Term n) where
  lookup : Proof Δ (Travel.slot (tableAt p) pc l)
  here : Proof Δ (part (tableAt p) (.unary .succ pc) l)
  grade : Proof Δ (Internal.lower N (required f))
  localBound : Proof Δ (Internal.lower (fst (snd (snd u))) (cost l))
  globalBound : Proof Δ (Internal.lower N (demand l))

def Ready.save (old : Ready Δ test p i g s (cutCell f ctx l r) pc w xs) :
    let N := (source test).budget p
    Saved Δ N p (Exit.page N s g) pc f l := by
  let N := (source test).budget p
  have h := Placement.cut old.site.here
  have e := (fstMap (cutPage N g (enough old.funds.localBound))).eqTrans (pairFields.left _ _)
  have b := cut (t := Birth.roof N (Exit.start N s g)) old.funds
    (replaceBound e.symmEq (.refl _) (withinSelf _))
  exact ⟨h.lookup,h.left,b.grade,b.left.localBound,b.left.globalBound⟩

def Saved.restore (old : Saved Δ N p u pc f l) (t a d v j z : Term n) :
    Funds Δ N (result t a d u v j z) l :=
  ⟨replaceBound (fstMap (restoredControls _ _ _ _ _ _ _)).symmEq (.refl _) old.localBound,
    old.globalBound⟩

end TreeScan.Travel.Funding

end TimeTravelZF.Aux.Replay.Numeric.Internal
