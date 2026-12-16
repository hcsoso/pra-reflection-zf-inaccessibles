import TimeTravelZF.FundReady

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Funding
open Script.Scan Anchor Lowering Exit Reindex Placement
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

variable {test : Program 4}

def Ready.change (old : Ready Δ test p i g s x pc w xs) (e : Proof Δ (.eq x y)) :
    Ready Δ test p i g s y pc w xs := by
  have c : Proof Δ (.eq (child x pc w xs) (child y pc w xs)) :=
    mapTwo .pairCode (mapTwo .nodeCode e (.refl _)) (.refl _)
  have here := place (x := y) (expand old.site.here (mapOne tableCode e))
  have m := mapOne Numeric.scan e
  exact ⟨⟨old.site.sync.changeControl c,here⟩,
    ⟨replaceBound (.refl _) (reserveMap (fstMap m)) old.funds.localBound,
      replaceBound (.refl _) (midMap m) old.funds.globalBound⟩⟩

def Ready.fresh (old : Ready Δ test p i g s (Fresh.tree ctx u l) pc w xs) :
    let N := (source test).budget p
    Ready Δ test p (Multi.four i) (Multi.finalTape N s g) (Multi.finalBoard N s g)
      l (.unary .succ pc) (Multi.extended N s g pc w) (Multi.finalInputs N s g u xs) := by
  let N := (source test).budget p
  have saved := Ready.save (f := Fresh.banks) (ctx := ctx) (l := Fresh.witness ctx u l)
    (r := Fresh.leaf ctx) old
  have back : Funds Δ N (Multi.restoredBoard N s g) (Fresh.witness ctx u l) :=
    saved.restore _ _ _ _ _ _
  have opened : Funds Δ N (Multi.afterOpen N s g) (Fresh.keep u l) :=
    unary (u := tagTerm 6 Fresh.bank) (ctx := push Fresh.banks ctx) back
      (afterBirth N (Multi.sent N s g) .one (enough back.localBound))
  exact ⟨Placement.fresh old.site (withinPrev (minimum old.funds.localBound)),
    unary (u := tagTerm 1 u) (ctx := Fresh.extension u) opened
      (afterBirth N (Multi.openTape N s g) .one (enough opened.localBound))⟩

def startFresh (test : Program 4) (e : Proof Δ (.eq (Reindex.root p) (Fresh.tree ctx u l))) :
    let N := (source test).budget p
    let s := initial N
    Ready Δ test p (.numeral 4) (Multi.finalTape N s .zero) (Multi.finalBoard N s .zero)
      l .one (Multi.extended N s .zero .zero Reindex.emptyFrame)
      (Multi.finalInputs N s .zero u .zero) :=
  Ready.fresh (ctx := ctx) (u := u) (l := l) ((beginRun test p).change e)

end TreeScan.Travel.Funding

end TimeTravelZF.Aux.Replay.Numeric.Internal
