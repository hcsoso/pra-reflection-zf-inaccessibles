import TimeTravelZF.BoundaryRaised
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}
namespace View
open Script.Scan TreeScan Target
open Source (cell)
variable {d r x y j g k m c u v : Term n}

def marksOf (b : Term n) := Travel.fst (Travel.snd (Travel.snd b))

def expand (b : Term n) :
    Proof Δ (.eq b (Target.body (Travel.fst b) (Travel.fst (Travel.snd b)) (marksOf b)
      (Travel.snd (Travel.snd (Travel.snd b))))) :=
  (dotEq b).symmEq

def insertMarks (b m : Term n) :=
  Target.body (Travel.fst b) (Travel.fst (Travel.snd b)) m (Travel.snd (Travel.snd b))

def undo (b : Term n) :
    Proof Δ (.eq (insertMarks (.binary new b .zero) (marksOf b)) b) := by
  let d := Travel.fst b
  let g := Travel.fst (Travel.snd b)
  let k := Travel.snd (Travel.snd (Travel.snd b))
  have e := (mapTwo new (expand (Δ := Δ) b) (.refl .zero)).eqTrans (newEq d g (marksOf b) k)
  have ds := (mapOne .leftCode e).eqTrans (pairFields.left _ _)
  have r := (mapOne .rightCode e).eqTrans (pairFields.right _ _)
  have gr := (mapOne .leftCode r).eqTrans (pairFields.left _ _)
  have ctl := (mapOne .rightCode r).eqTrans (pairFields.right _ _)
  exact (mapTwo .pairCode ds (mapTwo .pairCode gr (mapTwo .pairCode (.refl _) ctl))).eqTrans
    (expand b).symmEq

def newInject (h : Proof Δ (.eq (.binary new x .zero) (.binary new y .zero)))
    (e : Proof Δ (.eq (marksOf x) (marksOf y))) : Proof Δ (.eq x y) := by
  have r := mapOne .rightCode h
  exact (undo x).symmEq.eqTrans ((mapTwo .pairCode (mapOne .leftCode h)
    (mapTwo .pairCode (mapOne .leftCode r) (mapTwo .pairCode e (mapOne .rightCode r)))).eqTrans (undo y))

def recover (h : Proof Δ (same (Travel.snd s) y)) :
    Proof Δ (.eq y (matchingBoard s (marksOf y))) := by
  have e := h.symmEq.eqTrans (currentEq s (marksOf y))
  have a := (mapOne .rightCode (pairFields.right (Γ := Δ) (raised (Travel.dots s))
    (pair (Travel.Birth.diagram s) (pair (marksOf y) (Travel.Birth.controls s))))).eqTrans
      (pairFields.right _ _)
  exact newInject e ((mapOne .leftCode a).eqTrans (pairFields.left _ _)).symmEq

def agrees (N s t : Term n) :=
  Formula.eq (.ternary check N (.unary .succ s) (.unary .succ t)) .one

def restore (h : Proof Δ (agrees N s t)) :
    Proof Δ (pages (Travel.fst s) (Travel.fst t)) ×
    Proof Δ (.eq t (pair (Travel.fst t) (matchingBoard s (marksOf (Travel.snd t))))) := by
  have eq := mapThree check (.refl N) (mapOne .succ (PairRange.allPairs (Δ := Δ) s))
    (mapOne .succ (PairRange.allPairs t))
  have parts := read (eq.eqTrans h)
  exact ⟨parts.1,(PairRange.allPairs t).symmEq.eqTrans
    (mapTwo .pairCode (.refl _) (recover (s := s) parts.2))⟩

def roofPreserve (N s t c z : Term n) (h : Proof Δ (agrees N s t))
    (cond : Target.Marked c .one z (raised (Travel.dots s)) Δ) :
    Proof Δ (linked check N (.unary .succ (Travel.Birth.roof N s))
      (Target.birth (.unary .succ N) t c .one)) := by
  let p := Travel.fst t
  let m := marksOf (Travel.snd t)
  let b := matchingBoard s m
  let M := Term.unary .succ N
  have parts := restore h
  have out := (mapThree (Machine.birthCode 0) (.refl M) parts.2 (.refl (pair c .one))).eqTrans
    ((roofBirth M p b c).eqTrans (mapOne .succ (commitRoof M p b c)))
  have cmp := accept N (roofPages s p m parts.1) (roofSame N s p m c z parts.1 cond)
  exact linkEq (mapOne .succ (Travel.Birth.bornEq N s .zero)) out (.conjIntro (.succNotZero _) cmp)

def continuedRoof (h : Proof Δ (agrees N s t)) :
    Proof Δ (linked check N (.unary .succ (Travel.Birth.roof N s))
      (Target.birth (.unary .succ N) t .one .one)) :=
  roofPreserve N s t .one (mark (raised (Travel.dots s))) h (.inl ⟨.refl _,.refl _,.refl _⟩)
end View

end TimeTravelZF.Inaccessible.Deduction
