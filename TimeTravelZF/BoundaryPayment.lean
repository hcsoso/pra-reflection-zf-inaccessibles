import TimeTravelZF.BoundaryDrawGuard
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Pay
open View
variable {m u v : Term n}

def state (s p m c j : Term n) :=
  Target.board p (raised (Travel.dots s)) (diagram s) m c j

def payment (N s x k : Term n) := Term.app controlCode (args N s x k)

def resetEq (N x k : Term n) (one : Proof Δ (.eq (amount s) .one)) :
    Proof Δ (.eq (payment N s x k) (Target.pair N (.unary .succ x))) :=
  (outputControls _ _ _ _).symmEq.eqTrans (reset N x k one)

def debitEq (N x k : Term n) (ne : Proof Δ (Formula.eq (amount s) .one).neg) :
    Proof Δ (.eq (payment N s x k) (Target.pair (.unary .pred (amount s)) (pin s))) :=
  (outputControls _ _ _ _).symmEq.eqTrans (decrement N x k ne)

def oldPaid (N s x k : Term n) :
    Proof Δ (.eq (prepared N s x k)
      (Target.pair (Travel.fst s) (Target.pair (Travel.dots s)
        (Target.pair (diagram s) (payment N s x k))))) := by
  let xs := args N s x k
  have e : Proof Δ (.eq (.app (.proj 1) xs) s) := .equation (.proj 1 xs)
  have graph := unaryComp .leftCode _ xs (unaryComp .rightCode _ xs (unaryComp .rightCode _ xs e))
  exact (prepareEq _ _ _ _).eqTrans (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode graph (.refl _))))

def paid (N s x k p m c j : Term n) (past : Proof Δ (pages (Travel.fst s) p))
    (ctl : Proof Δ (.eq (payment N s x k) (Target.pair c j))) :
    Proof Δ (related check N (prepared N s x k) (state s p m c j)) := by
  have eq := (oldPaid (Δ := Δ) N s x k).eqTrans (mapTwo .pairCode (.refl _) (mapTwo .pairCode
    (.refl _) (mapTwo .pairCode (.refl _) ctl)))
  have now := sameOf (Δ := Δ) m (Target.pair c j) (.refl (raised (Travel.dots s))) (.refl (diagram s))
  exact (mapThree check (.refl _) (mapOne .succ eq) (.refl _)).eqTrans (View.accept N past now)

def code (s x k : Term n) := withRoofs (instructions s x k) k

def batchEq (s x k : Term n) :
    Proof Δ (.eq (batchAt s (Target.pair x k)) (code s x k)) := by
  have a := pairFields.left (Γ := Δ) x k
  have b := pairFields.right (Γ := Δ) x k
  exact mapTwo Lists.append (mapOne roofsCode b) (mapThree insCode b a (.refl _))

def lengthEq (N s x k : Term n) :
    Proof Δ (.eq (count (prepared N s x k)) (count s)) :=
  mapOne Lists.size (prepareDots _ _ _ _)

def after (L : BirthRules rel) (h : Proof Δ (related rel N (prepared N s x k) p))
    (ok : Proof Δ (Internal.lower (count s) (.unary .succ x))) (pos : Proof Δ (nonzeroTerm k)) :
    Proof Δ (linked rel N (.unary .succ (Travel.Birth.output N s x k))
      (.unary Machine.extract (run N p (code s x k)))) := by
  have len := lengthEq (Δ := Δ) N s x k
  have cmp := batch L h (replaceBound len.symmEq (.refl _) ok) pos
  have eq := mapTwo Lists.append (.refl (.unary roofsCode k))
    (mapThree insCode (.refl k) (.refl x) len.symmEq)
  exact linkEq (.refl _) (mapOne Machine.extract
    (mapTwo (Machine.batchFold 0) eq (.refl _))) cmp

structure Rules (rel : Program 3) extends BirthRules rel where
  view : ∀ {n : Nat} {Δ : List (Formula n)} {N s t : Term n},
    Proof Δ (related rel N s t) → Proof Δ (related check N s t)
  pay : ∀ {n : Nat} {Δ : List (Formula n)} {N s t x k c j : Term n},
    Proof Δ (related rel N s t) → Proof Δ (.eq (payment N s x k) (Target.pair c j)) →
    Proof Δ (related rel N (prepared N s x k) (state s (Travel.fst t) (marksOf (Travel.snd t)) c j))

def sharedRules : Rules check where
  toBirthRules := shared
  view := fun h => h
  pay := fun h ctl => paid _ _ _ _ _ _ _ _ (restore h).1 ctl

def draw (L : BirthRules rel) (N s x k p m c j : Term n)
    (h : Proof Δ (related rel N (prepared N s x k) (state s p m c j)))
    (ready : DrawReady Δ s x) (pos : Proof Δ (nonzeroTerm k)) :
    Proof Δ (linked rel N (.ternary Draw.program N s (Target.pair x k))
      (.ternary (Machine.drawCode 0) (.unary .succ N) (state s p m (.unary .succ c) j)
        (batchAt s (Target.pair x k)))) := by
  have step := after L h ready.base pos
  have charge := Target.charge (Machine.batchFold 0) (.unary .succ N) p (raised (Travel.dots s))
    (diagram s) m c j _ (batchLive s x pos)
  have e := (mapThree (Machine.drawCode 0) (.refl (.unary .succ N))
    (.refl (state s p m (.unary .succ c) j)) (batchEq s x k)).eqTrans charge
  exact linkEq (Travel.Birth.execute N ready pos) e step
end Pay

end TimeTravelZF.Inaccessible.Deduction.Sequence
