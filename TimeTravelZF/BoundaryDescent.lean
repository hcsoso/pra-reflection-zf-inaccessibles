import TimeTravelZF.BoundaryPayment
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Pay
open View
variable {m u v : Term n}

def stateEq (h : Proof Δ (related check N s t)) :
    Proof Δ (.eq t (state s (Travel.fst t) (marksOf (Travel.snd t)) (amount s) (pin s))) :=
  (restore h).2.eqTrans (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) (PairRange.allPairs _).symmEq))))

def allowed (N p m : Term n) (ok : DrawReady Δ s x) (one : Proof Δ (.eq (amount s) .one)) :
    Proof Δ (.eq (.ternary (Machine.permitted 0) N (state s p m (amount s) (pin s)) x) .one) := by
  let q := state s p m (amount s) (pin s)
  let xs : Fin 3 → Term n := Fin.cases N (Fin.cases q (Fin.cases x Fin.elim0))
  have st : Proof Δ (.eq (.app (.proj 1) xs) q) := .equation (.proj 1 xs)
  have arg : Proof Δ (.eq (.app Machine.arg xs) x) := .equation (.proj 2 xs)
  have b := Target.right st
  have ds := Target.left b
  have g := Target.left (Target.right b)
  have ptr := Target.right (Target.right (Target.right (Target.right b)))
  have len := (unaryComp Lists.size _ xs ds).eqTrans (mappedSize _ _ _)
  have w := (binaryComp .add _ _ xs (numeralEquation xs 0) len).eqTrans (zeroAdd _)
  have diff := (binaryComp .sub _ _ xs w arg).eqTrans (.impElim (zeroCases _) (diffLive ok.base))
  have edge := binaryComp Lists.member _ _ xs (unaryComp .rightCode _ xs g)
    (binaryComp .pairCode _ _ xs arg (unaryComp .pred _ xs ptr))
  refine takeSucc _ _ _ xs diff ?_
  refine Env.onList (pin s) ?_ ?_
  · exact takeZero _ _ _ xs ((PRA.under _ ptr).eqTrans assumeEq) (numeralEquation xs 1)
  · have live : Proof (nonzeroTerm (pin s) :: Δ) (nonzeroTerm (pin s)) := .logical (.premise .zero)
    have test := Proof.impElim (PRA.under _ (Proof.impElim ok.allowed one)) live
    exact takeSucc _ _ _ xs ((PRA.under _ ptr).eqTrans (.impElim (zeroCases _) live))
      ((PRA.under _ edge).eqTrans test)

def descend (N p m : Term n) (ok : DrawReady Δ s x) (one : Proof Δ (.eq (amount s) .one)) :
    Proof Δ (.eq (.ternary (Machine.descendCode 0) N (state s p m (amount s) (pin s)) x)
      (.unary .succ (state s p m N (.unary .succ x)))) := by
  let q := state s p m (amount s) (pin s)
  let xs : Fin 3 → Term n := Fin.cases N (Fin.cases q (Fin.cases x Fin.elim0))
  have st : Proof Δ (.eq (.app (.proj 1) xs) q) := .equation (.proj 1 xs)
  have b := Target.right st
  have r := Target.right b
  have ctl := binaryComp (Δ := Δ) .pairCode (.proj 0) _ xs (.equation (.proj 0 xs))
    (unaryComp .succ Machine.arg xs (.equation (.proj 2 xs)))
  have rest := binaryComp .pairCode _ _ xs (Target.left (Target.right r)) ctl
  have board := binaryComp .pairCode _ _ xs (Target.left b) (binaryComp .pairCode _ _ xs (Target.left r) rest)
  have reset := binaryComp .pairCode _ _ xs (Target.left st) board
  exact Orient.selectYes (p := Machine.permitted 0) (allowed N p m ok one)
    (unaryComp .succ Machine.reset xs reset)

def ordinary (L : Rules rel) (h : Proof Δ (related rel N s t))
    (live : Proof Δ (nonzeroTerm (.ternary Draw.program N s (Target.pair x k))))
    (ne : Proof Δ (Formula.eq (amount s) .one).neg) :
    Proof Δ (linked rel N (.ternary Draw.program N s (Target.pair x k))
      (.ternary (Machine.drawCode 0) (.unary .succ N) t (batchAt s (Target.pair x k)))) := by
  have ok := guardDraw live
  have pos : Proof Δ (.eq (amount s) (.unary .succ (.unary .pred (amount s)))) :=
    .impElim (zeroCases _) ok.1.available
  have e := (stateEq (L.view h)).eqTrans (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) (mapTwo .pairCode pos (.refl _))))))
  exact linkEq (.refl _) (mapThree (Machine.drawCode 0) (.refl _) e (.refl _))
    (draw L.toBirthRules N s x k _ _ _ _ (L.pay h (debitEq N x k ne)) ok.1 ok.2)

def refill (L : Rules rel) (h : Proof Δ (related rel N s t))
    (live : Proof Δ (nonzeroTerm (.ternary Draw.program N s (Target.pair x k))))
    (one : Proof Δ (.eq (amount s) .one)) :
    let z := Term.ternary (Machine.descendCode 0) (.unary .succ N) t x
    Proof Δ (nonzeroTerm z) × Proof Δ (linked rel N (.ternary Draw.program N s (Target.pair x k))
      (.ternary (Machine.drawCode 0) (.unary .succ N) (.unary .pred z) (batchAt s (Target.pair x k)))) := by
  have ok := guardDraw live
  have e := (mapThree (Machine.descendCode 0) (.refl (.unary .succ N)) (stateEq (L.view h)) (.refl x)).eqTrans
    (descend _ _ _ ok.1 one)
  have raw := (mapOne .pred e).eqTrans (predSucc _)
  exact ⟨liveEq e.symmEq (.succNotZero _),
    linkEq (.refl _) (mapThree (Machine.drawCode 0) (.refl _) raw (.refl _))
      (draw L.toBirthRules N s x k _ _ _ _ (L.pay h (resetEq N x k one)) ok.1 ok.2)⟩
end Pay

end TimeTravelZF.Inaccessible.Deduction.Sequence
