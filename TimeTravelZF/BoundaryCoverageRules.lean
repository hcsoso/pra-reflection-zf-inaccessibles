import TimeTravelZF.BoundaryCoverageCheck
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Coverage
open Travel Travel.Inputs Travel.Inputs.Archive Travel.Agreement.ProofTree.Depth
variable {z d u v w m r l g : Term n}

def storeCurrent (h : Proof Δ (related check N s t)) :
    Proof Δ (saved (snoc (fst s) (snd s))
      (Target.savedPage (fst t) (View.matchingBoard s (Journey.currentMarks t)))) := by
  have r := split h
  have len := View.pageLength (View.restore r.1).1
  have boardOk : Proof Δ (board (snd s) (View.matchingBoard s (Journey.currentMarks t))) :=
    change (.refl _) (marks _ _ _ _) r.2.2
  exact moveSaved (.refl _) (extendEq _ _).symmEq (save r.2.1 len boardOk)

def birthLink (h : Proof Δ (related check N s t))
    (out : Proof Δ (.eq y (.unary .succ (pair
      (Target.savedPage (fst t) (View.matchingBoard s (Journey.currentMarks t))) v))))
    (same : Proof Δ (View.same (Birth.page N s i) v))
    (now : Proof Δ (board (Birth.page N s i) v)) :
    Proof Δ (linked check N (.unary .succ (born N s i)) y) := by
  have past := View.roofPages s (fst t) (Journey.currentMarks t) (View.restore (split h).1).1
  exact linkEq (mapOne .succ (bornEq N s i)) out
    (.conjIntro (.succNotZero _) (join (View.accept N past same) (pack (storeCurrent h) now)))

def insertLink (N s t c x : Term n) (h : Proof Δ (related check N s t))
    (ok : Proof Δ (Internal.lower (count s) (.unary .succ x))) :
    Proof Δ (linked check N (.unary .succ (born N s (.unary .succ x)))
      (Target.birth (.unary .succ N) t c (View.Insert.instruction x))) := by
  let p := fst t
  let m := Journey.currentMarks t
  have r := split h
  have parts := View.restore r.1
  have out := (mapThree (Machine.birthCode 0) (.refl (.unary .succ N)) parts.2
    (.refl (pair c (View.Insert.instruction x)))).eqTrans (View.Insert.commit N p s m c x ok)
  have cov := insert N s (.unary .succ x) r.2.2 (.succNotZero _)
  exact birthLink h out (View.Insert.samePage N p s m c x parts.1)
    (moveBoard (.refl _) (View.Insert.updateEq N p s m c x)
      (packBoard _ _ _ _ (change (.refl _) (Target.nilRight m).symmEq cov)))

def roofLink (N s t : Term n) (h : Proof Δ (related check N s t)) :
    Proof Δ (linked check N (.unary .succ (Travel.Birth.roof N s))
      (Target.birth (.unary .succ N) t .one .one)) := by
  let p := fst t
  let m := Journey.currentMarks t
  let b := View.matchingBoard s m
  let M := Term.unary .succ N
  let d := View.raised (dots s)
  have r := split h
  have parts := View.restore r.1
  have out := (mapThree (Machine.birthCode 0) (.refl M) parts.2 (.refl (pair .one .one))).eqTrans
    ((Target.roofBirth M p b .one).eqTrans (mapOne .succ (Target.commitRoof M p b .one)))
  have cond : Target.Marked .one .one (Target.mark d) d Δ := .inl ⟨.refl _,.refl _,.refl _⟩
  have body := Target.roofGraphAt M p d (diagram s) m (controls s) .one (Target.mark d)
    (View.flatRaised (dots s)) cond
  exact birthLink h out (View.roofSame N s p m .one (Target.mark d) parts.1 cond)
    (moveBoard (.refl _) body (packBoard _ _ _ _ (roof N s r.2.2)))

def rules : Pay.Rules check where
  view := fun h => (split h).1
  pay := payment
  insert := insertLink
  roof := roofLink
def pasteGoal := ∀ {n : Nat} {Δ : List (Formula n)} {N s r x z y t j a b c d u v w : Term n},
  Proof Δ (related check N s r) → Guards Δ N s x z y t j a b c d u v w →
  Proof Δ (related check N (Travel.result s a d u v j z) (Journey.pasted s r a d u v j z))

def localOfPaste (paste : pasteGoal) : systems.Local (Ticks.joint check) :=
  Journey.Laws.localProof {
    toRules := rules
    start := fun b => start (.unary .succ b)
    marked := marked
    paste := paste }

end Coverage

end TimeTravelZF.Inaccessible.Deduction.Sequence
