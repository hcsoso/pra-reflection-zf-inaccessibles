import TimeTravelZF.BoundaryDescent
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Pay
open View
variable {m u v : Term n}

def fromLink (hx : Proof Δ (nonzeroTerm x)) (h : Proof Δ (linked rel N x y)) :
    Proof Δ (related rel N (.unary .pred x) (.unary .pred y)) := by
  have ex : Proof Δ (.eq x (.unary .succ (.unary .pred x))) := .impElim (zeroCases _) hx
  have ey : Proof Δ (.eq y (.unary .succ (.unary .pred y))) := .impElim (zeroCases _) (.conjLeft h)
  exact (mapThree rel (.refl _) ex.symmEq ey.symmEq).eqTrans (.conjRight h)

def raw (N x a : Term n) :
    Proof Δ (.eq (Pairing.use boards.oldDraw N x a)
      (.ternary Draw.program N (.unary .pred x) (Target.pair (Travel.fst a) (Travel.snd a)))) :=
  mapThree Draw.program (.refl _) (.refl _) (PairRange.allPairs _).symmEq

def targetEq (N x y a : Term n) :
    Proof Δ (.eq (boards.drawAt N x y a)
      (.ternary (Machine.drawCode 0) (.unary .succ N) (.unary .pred y)
        (batchAt (.unary .pred x) (Target.pair (Travel.fst a) (Travel.snd a))))) := by
  have e := (PairRange.allPairs (Δ := Δ) a).symmEq
  have k := mapOne .rightCode e
  have d := mapTwo Lists.append (mapOne roofsCode k)
    (mapThree insCode k (mapOne .leftCode e) (.refl (lengthOfBoard (.unary .pred x))))
  exact mapThree (Machine.drawCode 0) (.refl _) (.refl _) d

def Rules.drawAt (L : Rules rel) (N x y a : Term n)
    (hx : Proof Δ (nonzeroTerm x)) (h : Proof Δ (linked rel N x y))
    (ok : Proof Δ (nonzeroTerm (Pairing.use boards.oldDraw N x a)))
    (ne : Proof Δ (Formula.eq (counterOf (.unary .pred x)) .one).neg) :
    Proof Δ (linked rel N (Pairing.use boards.oldDraw N x a) (boards.drawAt N x y a)) := by
  have e := raw (Δ := Δ) N x a
  exact linkEq e (targetEq _ _ _ _) (ordinary L (fromLink hx h) (liveEq e ok) ne)

def Rules.refillAt (L : Rules rel) (N x y a : Term n)
    (hx : Proof Δ (nonzeroTerm x)) (h : Proof Δ (linked rel N x y))
    (ok : Proof Δ (nonzeroTerm (Pairing.use boards.oldDraw N x a)))
    (one : Proof Δ (.eq (counterOf (.unary .pred x)) .one)) :
    let z := boards.lowerAt N y a
    Proof Δ (nonzeroTerm z) × Proof Δ (linked rel N (Pairing.use boards.oldDraw N x a)
      (boards.drawAt N x z a)) := by
  have e := raw (Δ := Δ) N x a
  have out := refill L (fromLink hx h) (liveEq e ok) one
  exact ⟨out.1,linkEq e (targetEq _ _ _ _) out.2⟩

def Rules.simulation (L : Rules rel)
    (initial : ∀ {n : Nat} {Δ : List (Formula n)} (b : Term n),
      let N := Term.unary .succ b
      Proof Δ (linked rel N (boards.pairing.first N) (boards.beginAt N)))
    (travel : ∀ {n : Nat} {Δ : List (Formula n)} (b x y a : Term n),
      let N := Term.unary .succ b
      let u := Pairing.use boards.oldTrip N x a
      Proof Δ (nonzeroTerm x) → Proof Δ (linked rel N x y) → Proof Δ (nonzeroTerm u) →
      Proof Δ (linked rel N u (boards.tripAt N y a))) :
    boards.Simulation rel where
  start := initial
  draw := fun b => L.drawAt (.unary .succ b)
  refill := fun b => L.refillAt (.unary .succ b)
  trip := travel
end Pay

end TimeTravelZF.Inaccessible.Deduction.Sequence
