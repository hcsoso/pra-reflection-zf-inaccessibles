import TimeTravelZF.MultiFresh

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Multi
open Script.Scan Anchor Lowering Exit Reindex
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

def extended (N s g pc w : Term n) := Env.extended false (Exit.branch pc w) (obj N s g)
def inputs (N s g xs : Term n) := push (valueAt N s g) (push (tagTerm 3
  (pair (obj N s g) (valueAt N s g))) xs)
def afterOpen (N s g : Term n) := Reindex.board N (sent N s g) (restoredBoard N s g)
def openTape (N s g : Term n) := moveList (sent N s g) (restoredBoard N s g)
def finalBoard (N s g : Term n) := Reindex.board N (openTape N s g) (afterOpen N s g)
def finalTape (N s g : Term n) := moveList (openTape N s g) (afterOpen N s g)
def finalInputs (N s g u xs : Term n) := Reindex.subset (Fresh.extension u) u (inputs N s g xs)
def four (i : Term n) := Term.unary .succ (.unary .succ (.unary .succ (.unary .succ i)))

def freshBudget (N g : Term n) (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 4))) :
    Proof Δ (Internal.lower (Birth.amount (restoredBoard N s g)) (.numeral 3)) :=
  Exit.resumeBudget _ _ _ _ _ _ (withinPrev (withinPrev room)) room

variable {test : Program 4}

def freshRun (old : Synced Δ test p i g s (entry ctx u l pc w xs))
    (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 4)))
    (lookup : Proof Δ (Travel.slot (tableAt p) pc (Fresh.witness ctx u l))) :
    let N := (source test).budget p
    Synced Δ test p (four i) (finalTape N s g) (finalBoard N s g)
      (child l (.unary .succ pc) (extended N s g pc w) (finalInputs N s g u xs)) := by
  let N := (source test).budget p
  have back := freshReturn old room lookup
  have budget := freshBudget N g room
  have sel := newest (Δ := Δ) ctx xs Fresh.banks (tagTerm 3 (pair (obj N s g) (valueAt N s g)))
  have opened := back.forward (Reindex.objectStep (ctx := push Fresh.banks ctx)
    (d := Fresh.bank) (l := Fresh.keep u l) (pc := .unary .succ pc)
    (w := Exit.branch pc w) (xs := push (tagTerm 3 (pair (obj N s g) (valueAt N s g))) xs)
    back.state (withinPrev budget) sel)
  have left := spend N (sent N s g) (withinPrev budget) budget
  exact Reindex.Synced.keep (h := u) (ctx := Fresh.extension u) (l := l)
    (pc := .unary .succ pc) (w := extended N s g pc w) (xs := inputs N s g xs) opened left

def bankSelected (N s g xs : Term n) (hit : Proof Δ (mem u Fresh.bank)) :
    Proof Δ (Exit.selected u (finalInputs N s g u xs) Fresh.bank (valueAt N s g)) :=
  Reindex.retain hit (newest _ _ _ _)

def freshRead (N s g pc w : Term n) :
    Proof Δ (.eq (.binary objectAt (extended N s g pc w) .zero) (obj N s g)) :=
  .conjLeft (Env.objectReads _ _ .zero)

end TreeScan.Travel.Multi

end TimeTravelZF.Aux.Replay.Numeric.Internal
