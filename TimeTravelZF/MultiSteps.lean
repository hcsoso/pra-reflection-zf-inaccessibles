import TimeTravelZF.MultiCommon

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Multi
open Script.Scan Anchor Lowering Exit Reindex
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

variable {test : Program 4}

def commonStep
    (old : Synced Δ test p i g s (leaf 17 (pair a b) ctx pc w xs))
    (room : Proof Δ (Reindex.room s))
    (sel : Proof Δ (Exit.selected ctx xs (neg (commonTarget a b)) (denial y r frame deps)))
    (saved : Reserve Δ ((source test).budget p) s y r j c d past pivot k)
    (credit : Proof Δ (Internal.lower k .one)) :
    let N := (source test).budget p
    Synced Δ test p (.unary .succ i) (push (Travel.move y r y r j) (moveList g s))
      (result (board N g s) c d past pivot j r)
      (Exit.next (tableAt p) frame deps (commonArg (Birth.count s)) j) := by
  have ok := Proof.conjLeft (Proof.conjRight old.state)
  have play := (empty ok).draw (Anchor.ready (Proof.conjRight ok) room) (Proof.succNotZero .zero)
  have ret := Birth.positiveReturn (index s g) saved credit (Proof.succNotZero .zero)
  exact finish old play ret (commonEmit _ _ _ _ _ _ sel)

def bankStep
    (old : Synced Δ test p i g s (leaf 21 .zero ctx pc w xs))
    (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 3)))
    (sel : Proof Δ (Exit.selected ctx xs (neg Fresh.banks) (denial y r frame deps)))
    (saved : Reserve Δ ((source test).budget p) s y r j c d past pivot k)
    (credit : Proof Δ (Internal.lower k .one)) :
    let N := (source test).budget p
    Synced Δ test p (.unary .succ i) (push (Travel.move y r y r j) (bankMoves s g))
      (result (bankBoard N s g) c d past pivot j r)
      (Exit.next (tableAt p) frame deps (bankArg (Birth.count s)) j) := by
  have ok := Proof.conjLeft (Proof.conjRight old.state)
  have prev := Birth.preserve (index s g) (.numeral 3) saved
  have ret := Birth.positiveReturn (bankBase s) prev credit (Proof.succNotZero .zero)
  exact finish old (playBank ok room) ret (bankEmit _ _ _ _ _ _ sel)

end TreeScan.Travel.Multi

end TimeTravelZF.Aux.Replay.Numeric.Internal
