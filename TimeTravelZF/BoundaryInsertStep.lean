import TimeTravelZF.BoundaryInsertPlan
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

namespace Insert
open Travel.Grid Travel.Birth

def samePage (N p s m c x : Term n) (past : Proof Δ (pages (Travel.fst s) p)) :
    Proof Δ (same (page N s (.unary .succ x)) (insertBoard N p s m c x)) := by
  have dot := raisedBirth N s (.unary .succ x) p (pageLength past)
  have ds := dot.eqTrans (mapTwo Lists.append (.refl _)
    (mapTwo .nodeCode (mapTwo .pairCode (.refl _) (mapTwo .pairCode (succBranch _ _ _) (.refl _))) (.refl _)))
  exact (sameOf m (controls s) ds (.refl (update s (.unary .succ x)))).eqTrans
    (mapTwo new (updateEq N p s m c x).symmEq (.refl _))

def preserve (N s t c x : Term n) (h : Proof Δ (agrees N s t))
    (ok : Proof Δ (Internal.lower (count s) (.unary .succ x))) :
    Proof Δ (linked check N (.unary .succ (born N s (.unary .succ x)))
      (Target.birth (.unary .succ N) t c (instruction x))) := by
  let p := Travel.fst t
  let m := marksOf (Travel.snd t)
  have parts := restore h
  have out := (mapThree (Machine.birthCode 0) (.refl (.unary .succ N)) parts.2
    (.refl (pair c (instruction x)))).eqTrans (commit N p s m c x ok)
  have cmp := accept N (roofPages s p m parts.1) (samePage N p s m c x parts.1)
  exact linkEq (mapOne .succ (bornEq N s (.unary .succ x))) out (.conjIntro (.succNotZero _) cmp)
end Insert
end View

end TimeTravelZF.Inaccessible.Deduction


namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i : Term n} {rel : Program 3}

def related (rel : Program 3) (N s t : Term n) :=
  Formula.eq (.ternary rel N (.unary .succ s) (.unary .succ t)) .one

structure BirthRules (rel : Program 3) where
  insert : ∀ {n : Nat} {Δ : List (Formula n)} (N s t c x : Term n),
    Proof Δ (related rel N s t) → Proof Δ (Internal.lower (count s) (.unary .succ x)) →
    Proof Δ (linked rel N (.unary .succ (born N s (.unary .succ x)))
      (Target.birth (.unary .succ N) t c (View.Insert.instruction x)))
  roof : ∀ {n : Nat} {Δ : List (Formula n)} (N s t : Term n), Proof Δ (related rel N s t) →
    Proof Δ (linked rel N (.unary .succ (Travel.Birth.roof N s))
      (Target.birth (.unary .succ N) t .one .one))

def shared : BirthRules View.check where
  insert := View.Insert.preserve
  roof := fun _ _ _ h => View.continuedRoof h

def run (N p a : Term n) := Target.runBatch (Machine.birthCode 0) (.unary .succ N) p a

def frame (rel : Program 3) (N p a c s : Term n) :=
  let q := run N p a
  Formula.conj (.eq q (Target.packed c (tl q))) (related rel N s (tl q))

def frameOf (e : Proof Δ (.eq (run N p a) (Target.packed c t)))
    (h : Proof Δ (related rel N s t)) : Proof Δ (frame rel N p a c s) := by
  have val := (mapOne .rightCode ((mapOne .pred e).eqTrans (Target.unpack c t))).eqTrans
    (pairFields.right _ _)
  exact .conjIntro (e.eqTrans (mapTwo .nodeCode (.refl _) val.symmEq))
    ((mapThree rel (.refl _) (.refl _) (mapOne .succ val)).eqTrans h)

def begin (h : Proof Δ (related rel N s p)) : Proof Δ (frame rel N p .zero .zero s) :=
  frameOf (Target.start _ _ _) h

def advance (prev : Proof Δ (frame rel N p a c s))
    (h : Proof Δ (linked rel N (.unary .succ t)
      (Target.birth (.unary .succ N) (tl (run N p a)) c i))) :
    Proof Δ (frame rel N p (.binary .nodeCode i a) .one t) := by
  let r := Target.birth (.unary .succ N) (tl (run N p a)) c i
  have e : Proof Δ (.eq r (.unary .succ (.unary .pred r))) := .impElim (zeroCases _) (.conjLeft h)
  exact frameOf (Target.extend (i := i) (.conjLeft prev) e)
    ((mapThree rel (.refl _) (.refl _) e.symmEq).eqTrans (.conjRight h))

def finish (h : Proof Δ (frame rel N p a c s)) :
    Proof Δ (linked rel N (.unary .succ s) (.unary Machine.extract (run N p a))) :=
  linkEq (.refl _) (Target.finish (.conjLeft h)) (.conjIntro (.succNotZero _) (.conjRight h))

end TimeTravelZF.Inaccessible.Deduction.Sequence
