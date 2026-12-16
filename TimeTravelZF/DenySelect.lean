import TimeTravelZF.DenyTransfer

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Denials
open Script.Scan Anchor Lowering Exit Reindex Placement Funding
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

variable {test : Program 4} {key : Term n}

/-- The formula and the physical input are read at one and the same index. -/
def chosen (N p s ctx xs y t j a d u v key f l frame deps : Term n) :=
  Formula.conj (found ctx (neg f))
    (.conj (Exit.selected ctx xs (neg f) (denial y t (Exit.branch key frame) deps))
      (usable N p s y t j a d u v key f l))

def newestCut (old : Funding.Ready Δ test p i g s (cutCell f ctx l r) pc w xs) :
    let N := (source test).budget p
    let q := Exit.start N s g
    let m := Birth.count q
    Proof Δ (chosen N p (Exit.dst N s g) (push (neg f) ctx)
      (Exit.saved N s g (Exit.branch pc w) xs) m (.unary .succ m) m
      (Birth.fresh N q) (Birth.mark N q) (Exit.page N s g) (Birth.fresh N q) pc f l w xs) :=
  .conjIntro (foundHead _ (.refl _)) (.conjIntro (newest _ _ _ _) (issue old))

def olderCut (g pc w : Term n) (ne : Proof Δ (Formula.eq (neg h) (neg f)).neg)
    (src : Proof Δ (chosen N p s ctx xs y t j a d u v key f l frame deps)) :
    Proof Δ (chosen N p (Exit.dst N s g) (push (neg h) ctx)
      (Exit.saved N s g (Exit.branch pc w) xs) y t j a d u v key f l frame deps) :=
  .conjIntro (foundTail _ (.conjLeft src)) (.conjIntro (older _ ne (.conjLeft (.conjRight src)))
    (advance (index s g) .one (.conjRight (.conjRight src))))

def keep (g : Term n) (hit : Proof Δ (mem h (neg f)))
    (src : Proof Δ (chosen N p s ctx xs y t j a d u v key f l frame deps)) :
    Proof Δ (chosen N p (board N g s) h (Reindex.subset ctx h xs)
      y t j a d u v key f l frame deps) :=
  .conjIntro (search hit) (.conjIntro (Reindex.retain hit (.conjLeft (.conjRight src)))
    (advance (index s g) .zero (.conjRight (.conjRight src))))

def clash (old : Funding.Ready Δ test p i g s (clashAddr f ctx) pc w xs)
    (src : Proof Δ (chosen ((source test).budget p) p s ctx xs y t j a d u v key f l frame deps))
    (pos : Proof Δ (Exit.selected ctx xs f arg)) :
    Funding.Ready Δ test p (.unary .succ i) (push (Travel.move y t y t j) g)
      (result s a d u v j t) l (.unary .succ key) (Exit.branch key frame) (shifted arg j deps) := by
  have q := Proof.conjRight src
  have h := Proof.conjRight q
  exact (rowOf (.conjLeft h)).clash old (.conjLeft q) pos (useLive (.conjRight h))

def bank (old : Funding.Ready Δ test p i g s (Funding.terminal 21 .zero ctx) pc w xs)
    (src : Proof Δ (chosen ((source test).budget p) p s ctx xs y t j a d u v key Fresh.banks l frame deps)) :
    let N := (source test).budget p
    Funding.Ready Δ test p (.unary .succ i) (push (Travel.move y t y t j) (Multi.bankMoves s g))
      (result (Multi.bankBoard N s g) a d u v j t) l (.unary .succ key) (Exit.branch key frame)
      (shifted (Multi.bankArg (Birth.count s)) j deps) := by
  have q := Proof.conjRight src
  have h := Proof.conjRight q
  exact (rowOf (.conjLeft h)).bank old (.conjLeft q)
    (unpack (.conjLeft (.conjRight h))) (positive _)

def common (old : Funding.Ready Δ test p i g s (Funding.terminal 17 (pair b c) ctx) pc w xs)
    (src : Proof Δ (chosen ((source test).budget p) p s ctx xs y t j a d u v key
      (Multi.commonTarget b c) l frame deps)) :
    let N := (source test).budget p
    Funding.Ready Δ test p (.unary .succ i) (push (Travel.move y t y t j) (moveList g s))
      (result (board N g s) a d u v j t) l (.unary .succ key) (Exit.branch key frame)
      (shifted (Multi.commonArg (Birth.count s)) j deps) := by
  have q := Proof.conjRight src
  have h := Proof.conjRight q
  exact (rowOf (.conjLeft h)).common old (.conjLeft q)
    (unpack (.conjLeft (.conjRight h))) (positive _)

end TreeScan.Travel.Denials

end TimeTravelZF.Aux.Replay.Numeric.Internal
