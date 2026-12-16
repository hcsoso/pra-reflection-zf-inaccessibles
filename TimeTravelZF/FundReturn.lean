import TimeTravelZF.FundFresh

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Funding
open Script.Scan Anchor Lowering Exit Reindex Placement
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

variable {test : Program 4} {key : Term n}

def shifted (arg j deps : Term n) := push (.binary sendCode arg (.unary .succ j)) deps

def Saved.resume (row : Saved Δ ((source test).budget p) p u key f l)
    (back : Synced Δ test p i g (result s a d u v j t)
      (Exit.next (tableAt p) (Exit.branch key frame) deps arg j)) :
    Ready Δ test p i g (result s a d u v j t) l (.unary .succ key)
      (Exit.branch key frame) (shifted arg j deps) :=
  ⟨⟨back.changeControl (mapTwo .pairCode (branchTarget frame row.lookup) (.refl _)),row.here⟩,
    row.restore _ _ _ _ _ _⟩

def Saved.clash (row : Saved Δ ((source test).budget p) p u key f l)
    (old : Ready Δ test p i g s (clashAddr f h) pc w xs)
    (sel : Proof Δ (Exit.selected h xs (neg f) (denial y t (Exit.branch key frame) deps)))
    (pos : Proof Δ (Exit.selected h xs f arg))
    (ret : Return Δ ((source test).budget p) s y t j a d u v y) :
    Ready Δ test p (.unary .succ i) (push (Travel.move y t y t j) g)
      (result s a d u v j t) l (.unary .succ key) (Exit.branch key frame) (shifted arg j deps) :=
  row.resume (old.site.sync.forward (resumeClash old.site.sync.state sel pos ret))

def terminal (op : Nat) (data ctx : Term n) :=
  Stock.cellTerm .zero (tagTerm op data) ctx .zero .zero

def Saved.common (row : Saved Δ ((source test).budget p) p u key (Multi.commonTarget a b) l)
    (old : Ready Δ test p i g s (terminal 17 (pair a b) ctx) pc w xs)
    (sel : Proof Δ (Exit.selected ctx xs (neg (Multi.commonTarget a b))
      (denial y r (Exit.branch key frame) deps)))
    (res : Reserve Δ ((source test).budget p) s y r j c d u v k)
    (credit : Proof Δ (Internal.lower k .one)) :
    let N := (source test).budget p
    Ready Δ test p (.unary .succ i) (push (Travel.move y r y r j) (moveList g s))
      (result (board N g s) c d u v j r) l (.unary .succ key) (Exit.branch key frame)
      (shifted (Multi.commonArg (Birth.count s)) j deps) :=
  row.resume (Multi.commonStep (pc := pc) (w := w) old.site.sync
    (enough old.funds.localBound) sel res credit)

def Saved.bank (row : Saved Δ ((source test).budget p) p u key Fresh.banks l)
    (old : Ready Δ test p i g s (terminal 21 .zero ctx) pc w xs)
    (sel : Proof Δ (Exit.selected ctx xs (neg Fresh.banks)
      (denial y r (Exit.branch key frame) deps)))
    (res : Reserve Δ ((source test).budget p) s y r j c d u v k)
    (credit : Proof Δ (Internal.lower k .one)) :
    let N := (source test).budget p
    Ready Δ test p (.unary .succ i) (push (Travel.move y r y r j) (Multi.bankMoves s g))
      (result (Multi.bankBoard N s g) c d u v j r) l (.unary .succ key) (Exit.branch key frame)
      (shifted (Multi.bankArg (Birth.count s)) j deps) :=
  row.resume (Multi.bankStep (pc := pc) (w := w) old.site.sync
    (withinPrev (withinPrev (minimum old.funds.localBound))) sel res credit)

end TreeScan.Travel.Funding

end TimeTravelZF.Aux.Replay.Numeric.Internal
