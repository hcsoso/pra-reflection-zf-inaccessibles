import TimeTravelZF.ArchiveRound

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past : Term n}

/-- Only these two observations of a formula affect the top-level denial
check. They do not by themselves imply equality of closed formulas. -/
def agrees (f h : Term n) :=
  Formula.conj (.eq (hd f) (hd h)) (.eq (Denials.rank f) (Denials.rank h))

def changeGrade (e : Proof Δ (.eq (required f) (required h)))
    (src : Proof Δ (Denials.usable N p s y z j b d u v pc f l)) :
    Proof Δ (Denials.usable N p s y z j b d u v pc h l) := by
  have row := Denials.rowOf (Proof.conjLeft src)
  have res := Denials.unpack (Proof.conjLeft (Proof.conjRight src))
  exact .conjIntro (Denials.makeRecord
    ⟨row.lookup,row.here,replaceBound (.refl _) e row.grade,row.localBound,row.globalBound⟩
    (.conjLeft (.conjLeft src))) (.conjIntro (Denials.pack
    ⟨res.live,res.page,res.origin,res.full,replaceBound (.refl _) e res.creditBound⟩)
    (.conjRight (.conjRight src)))

def bodyGrade (same : Proof Δ (agrees f h)) (tag : Proof Δ (.eq (hd h) (.numeral 8))) :
    Proof Δ (.eq (required (tl f)) (required (tl h))) := by
  have a := tagShape ((Proof.conjLeft same).eqTrans tag)
  have b := tagShape tag
  exact (Denials.negRank _).symmEq.eqTrans ((mapOne gradeCode a.symmEq).eqTrans
    ((Proof.conjRight same).eqTrans ((mapOne gradeCode b).eqTrans (Denials.negRank _))))

def retarget (same : Proof Δ (agrees f h)) (old : Proof Δ (row Annotation.test (world N p s) f x t)) :
    Proof Δ (row Annotation.test (world N p s) h x t) := by
  let P := Formula.eq (hd h) (.numeral 8)
  refine Orient.split P ?_ ?_
  · have tag : Proof (P :: Δ) P := assumeEq
    have hs := PRA.under P same
    have a := tagShape ((Proof.conjLeft hs).eqTrans tag)
    have b' := tagShape tag
    have prev := extract (N := N) (p := p) (s := s)
      (Inputs.change a (.refl _) (.refl _) (PRA.under _ old))
    have target := accept (t := t) (x := x) (N := N) (p := p) (s := s) (f := tl h)
      (.conjIntro (.conjLeft prev) (changeGrade (bodyGrade hs tag) (.conjRight prev)))
    exact Inputs.change b'.symmEq (.refl _) (.refl _) target
  · have ne : Proof (P.neg :: Δ) (Formula.eq h (neg (tl h))).neg := by
      refine .impIntro (.impElim (.logical (.premise (.succ .zero))) ?_)
      exact (mapOne .leftCode (mapOne .pred assumeEq)).eqTrans (headEq _ _)
    exact other _ _ _ ne

end TreeScan.Travel.Inputs.Archive

end TimeTravelZF.Aux.Replay.Numeric.Internal
