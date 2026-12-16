import TimeTravelZF.SiteChildren

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Placement
open Script.Scan Anchor Lowering Exit Reindex
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

def leafRows (u g l r : Term n) :
    Proof Δ (.eq (entries (Stock.cellTerm .zero u g l r)) .zero) := by
  have h := summaryFields (Δ := Δ) .zero u g l r
  apply expose
  apply stop (f := last) 0 lastMap h.shape
  apply peel
  apply second
  exact numeralEquation _ 0

structure AtTree (Δ : List (Formula n)) (test : Program 4) (p i g s x pc w xs : Term n) where
  sync : Synced Δ test p i g s (child x pc w xs)
  here : Proof Δ (part (tableAt p) pc x)

variable {test : Program 4}

def root (test : Program 4) (p : Term n) :
    AtTree Δ test p .zero .zero (initial ((source test).budget p)) (Reindex.root p)
      .zero Reindex.emptyFrame .zero :=
  ⟨beginSync test p,start _⟩

def AtTree.keep (old : AtTree Δ test p i g s (unaryCell 1 h ctx l) pc w xs)
    (enough : Proof Δ (room s)) :
    AtTree Δ test p (.unary .succ i) (moveList g s) (board ((source test).budget p) g s)
      l pc w (Reindex.subset ctx h xs) :=
  ⟨Synced.keep (h := h) (ctx := ctx) (l := l) old.sync enough,
    unary (u := tagTerm 1 h) (ctx := ctx) old.here⟩

def right (old : AtTree Δ test p i g s (cutCell f ctx l r) pc w xs)
    (enough : Proof Δ (room s)) :
    let N := (source test).budget p
    AtTree Δ test p (.unary .succ i) (Exit.moves s g) (dst N s g)
      r (.binary skipLeft pc l) w (saved N s g (Exit.branch pc w) xs) :=
  ⟨Synced.cut (f := f) (ctx := ctx) (l := l) (r := r) old.sync enough,
    (cut old.here).right⟩

def fresh (old : AtTree Δ test p i g s (Fresh.tree ctx u l) pc w xs)
    (enough : Proof Δ (Internal.lower (Birth.amount s) (.numeral 4))) :
    let N := (source test).budget p
    AtTree Δ test p (Multi.four i) (Multi.finalTape N s g) (Multi.finalBoard N s g)
      l (.unary .succ pc) (Multi.extended N s g pc w) (Multi.finalInputs N s g u xs) := by
  have children := cut (f := Fresh.banks) (ctx := ctx) (l := Fresh.witness ctx u l)
    (r := Fresh.leaf ctx) old.here
  have keep := unary (u := tagTerm 6 Fresh.bank) (ctx := push Fresh.banks ctx)
    (l := Fresh.keep u l) children.left
  exact ⟨Multi.freshRun old.sync enough children.lookup,
    unary (u := tagTerm 1 u) (ctx := Fresh.extension u) keep⟩

end TreeScan.Travel.Placement

end TimeTravelZF.Aux.Replay.Numeric.Internal
