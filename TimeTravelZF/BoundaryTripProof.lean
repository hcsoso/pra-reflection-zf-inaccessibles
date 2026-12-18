import TimeTravelZF.BoundaryTravelExecution
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Journey
open Travel View
variable {z d u v w m r l : Term n} {xs : Fin 3 → Term n} {f q : Program 3}

def currentMarks (r : Term n) := marksOf (snd r)

def pasted (s r a d u v j z : Term n) :=
  pair (fst r) (copied s (fst r) (currentMarks r) a d u v j z)

structure Laws (rel : Program 3) extends Pay.Rules rel where
  start : ∀ {n : Nat} {Δ : List (Formula n)} (b : Term n),
    let N := Term.unary .succ b
    Proof Δ (linked rel N (boards.pairing.first N) (boards.beginAt N))
  marked : ∀ {n : Nat} {Δ : List (Formula n)} {N s r x z a b : Term n},
    Proof Δ (related rel N s r) → Proof Δ (slot (dots s) x a) → Proof Δ (slot (dots s) z b) →
    Proof Δ (companion x a b) → Proof Δ (mem (currentMarks r) (pair x z))
  paste : ∀ {n : Nat} {Δ : List (Formula n)} {N s r x z y t j a b c d u v w : Term n},
    Proof Δ (related rel N s r) → Guards Δ N s x z y t j a b c d u v w →
    Proof Δ (related rel N (Travel.result s a d u v j z) (pasted s r a d u v j z))

def addrEq (x z y t j : Term n) :
    Proof Δ (.eq (address (fields x z y t j)) (addr x z t j)) := by
  have r := pairFields.right (Γ := Δ) x (pair z (pair y (pair t j)))
  have a := (mapOne .leftCode r).eqTrans (pairFields.left _ _)
  have b := (mapOne .rightCode r).eqTrans (pairFields.right _ _)
  exact mapTwo .pairCode (pairFields.left _ _) (mapTwo .pairCode a
    ((mapOne .rightCode b).eqTrans (pairFields.right _ _)))

def Laws.travel (L : Laws rel) (h : Proof Δ (related (Ticks.joint rel) N s r))
    (guard : Guards Δ N s x z y t j a b c d u v w) :
    Proof Δ (linked (Ticks.joint rel) N (.ternary Trip.program N s (fields x z y t j))
      (.ternary (Machine.travelCode 0) (.unary .succ N) r (address (fields x z y t j)))) := by
  have parts := Ticks.split h
  have cmp := restore (L.view parts.1)
  have mark := L.marked parts.1 guard.key guard.upper guard.left
  have time := Ticks.agreeTime parts.2 guard
  have e := (mapThree (Machine.travelCode 0) (.refl (.unary .succ N)) cmp.2 (addrEq x z y t j)).eqTrans
    (execute guard cmp.1 mark time)
  have out : Proof Δ (linked rel N (.unary .succ (Travel.result s a d u v j z))
      (.unary .succ (pasted s r a d u v j z))) :=
    .conjIntro (.succNotZero _) (L.paste parts.1 guard)
  exact linkEq (Travel.execute guard) e (Ticks.trip h guard out)

def fieldsEq (a : Term n) :
    Proof Δ (.eq a (fields (fst a) (fst (snd a)) (fst (snd (snd a)))
      (fst (snd (snd (snd a)))) (snd (snd (snd (snd a)))))) := by
  have e := PairRange.allPairs (Δ := Δ) (snd (snd (snd a)))
  have b := (mapTwo .pairCode (.refl _) e).eqTrans (PairRange.allPairs (snd (snd a)))
  have c := (mapTwo .pairCode (.refl _) b).eqTrans (PairRange.allPairs (snd a))
  exact ((mapTwo .pairCode (.refl _) c).eqTrans (PairRange.allPairs a)).symmEq

def addressCong (e : Proof Δ (.eq a b)) :
    Proof Δ (.eq (address a) (address b)) :=
  mapTwo .pairCode (mapOne .leftCode e) (mapTwo .pairCode (mapOne .leftCode (mapOne .rightCode e))
    (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode e))))

def Laws.tripAt (L : Laws rel) (N x y a : Term n)
    (hx : Proof Δ (nonzeroTerm x)) (h : Proof Δ (linked (Ticks.joint rel) N x y))
    (ok : Proof Δ (nonzeroTerm (Pairing.use boards.oldTrip N x a))) :
    Proof Δ (linked (Ticks.joint rel) N (Pairing.use boards.oldTrip N x a) (boards.tripAt N y a)) := by
  have e := fieldsEq (Δ := Δ) a
  have old := mapThree Trip.program (.refl N) (.refl (.unary .pred x)) e
  have fresh := mapThree (Machine.travelCode 0) (.refl (.unary .succ N)) (.refl (.unary .pred y))
    (addressCong e)
  exact linkEq old fresh (L.travel (Pay.fromLink hx h) (TripRead.guards (liveEq old ok)))

def Laws.localProof (L : Laws rel) : systems.Local (Ticks.joint rel) :=
  reduceBoards ((Ticks.rules L.toRules).simulation
    (fun b => Ticks.start _ (L.start b)) (fun b => L.tripAt (.unary .succ b)))
end Journey

end TimeTravelZF.Inaccessible.Deduction.Sequence
