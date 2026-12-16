import TimeTravelZF.MatrixContext

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Compare
open Script.Scan Lowering Single ZF.Bisimulation

variable {q : Program 3} {x y a b g d l r : Term n}

structure Paths (q : Program 3) where
  keep : Includes (Keep.rule 3) q
  cuts : Includes cutRule q
  clashes : Includes clashRule q
  unpack : Includes unpackRule q
  insert : Includes insertedRule q
  split : Includes splitRule q

def paths (extra : Program 3) : Paths (checker extra) :=
  ⟨Close.more (.first .here),logicalCut _,logicalClash _,logicalUnpack _,logicalKeep _,logicalSplit _⟩

variable {xs : Fin 2 → Term n} {u v c p w : Program 2}

def flip (h : Paths q) (ha : Proof Δ (.eq (.app u xs) a)) (hg : Proof Δ (.eq (.app c xs) g))
    (mem : Proof Δ (present g (twice a))) (sub : Proof Δ (Keep.included (push a g) 3 b))
    (prev : Proof Δ (rawAt q (.app p xs) b)) :
    Proof Δ (rawAt q (.app (Source.Matrix.flipP u c p) xs) g) := by
  have ok := Keep.weaken h.keep (.refl (.app p xs)) (binaryComp .nodeCode _ _ xs ha hg) sub prev
  have e := buildCell 1 (fixedEq 5 ha) hg (.refl (.app (Source.weakenP p (Source.Matrix.cons u c)) xs))
    (numeralEquation xs 0)
  exact transport ((mapOne lowerCode e).eqTrans (lowerNeg _ _ _)) (.refl _)
    (lowerDoubleIntro h.cuts h.clashes mem ok)

def unpackPair (h : Paths q) (ha : Proof Δ (.eq (.app u xs) a))
    (hb : Proof Δ (.eq (.app v xs) b)) (hg : Proof Δ (.eq (.app c xs) g))
    (mem : Proof Δ (present g (targetJoin a b)))
    (prev : Proof Δ (rawAt q (.app p xs) (push a (push b g)))) :
    Proof Δ (rawAt q (.app (Source.Matrix.unpackP u v c p) xs) g) := by
  have e := buildCell 1 (fixedEq 3 (binaryComp .pairCode _ _ xs ha hb)) hg
    (.refl (.app p xs)) (numeralEquation xs 0)
  exact transport ((mapOne lowerCode e).eqTrans (lowerPass 3 (by decide) _ _ _)) (.refl _)
    (unpackIntro h.unpack mem prev)

def branch (h : Paths q) (ha : Proof Δ (.eq (.app u xs) a))
    (hb : Proof Δ (.eq (.app v xs) b)) (hg : Proof Δ (.eq (.app c xs) g))
    (mem : Proof Δ (present g (tagTerm 8 (targetJoin a b))))
    (left : Proof Δ (rawAt q (.app p xs) (deniedCtx a g)))
    (right : Proof Δ (rawAt q (.app w xs) (deniedCtx b g))) :
    Proof Δ (rawAt q (.app (Source.Clause.branch u v c p w) xs) g) := by
  have e := buildCell 2 (fixedEq 4 (binaryComp .pairCode _ _ xs ha hb)) hg
    (.refl (.app p xs)) (.refl (.app w xs))
  exact transport ((mapOne lowerCode e).eqTrans (lowerSplitEq _ _ _ _ _)) (.refl _)
    (lowerSplitIntro h.cuts h.insert h.split mem left right)

end TreeScan.Compare
end TimeTravelZF.Aux.Replay.Numeric.Internal
