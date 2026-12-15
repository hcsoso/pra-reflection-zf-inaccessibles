import TimeTravelZF.TraceGrowth

/-! Arithmetic calculations can change the label of a representative.
They need not change any of its object witnesses. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Trace
open F Der Rows
open TimeTravelZF.Aux.Union (tail)

variable {n m x y z : Nat} {Γ : Ctx} {p i j : Num}

def relabel (hi : width i ≤ m) (hj : width j ≤ m) (e : Calculation Γ i j)
    (a : represents i x ∈ Γ) (bad : (represents j x).neg ∈ Γ) : Der n m Γ := by
  apply assertNumberEq hi hj
  · exact calculate (e.weaken (fun _ h => List.mem_cons_of_mem _ h)) (List.mem_cons_self ..)
  apply useRep (List.mem_cons_of_mem _ a)
  refine cut (A := row j 0) ⟨Nat.succ_pos _,hj⟩ ?_ ?_
  · exact giveRep (u := 0) (x := x+1) (by omega) (List.mem_cons_self ..)
      (tail (List.mem_cons_self ..))
      (List.mem_cons_of_mem _ (tail (shiftDeny (liftRep ..) (List.mem_cons_of_mem _ bad))))
  · exact rowEq (a := i) (x := 0) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (.hyp (List.mem_cons_of_mem _ (upTwo (List.mem_cons_self ..)))) (List.mem_cons_self ..)

def usingLabel (hi : width i ≤ m) (hj : width j ≤ m) (hx : x < n)
    (e : Calculation Γ i j) (a : represents i x ∈ Γ)
    (next : Der n m (represents j x :: Γ)) : Der n m Γ :=
  cut (fitRep hj hx) next (relabel hi hj (e.weaken (fun _ h => List.mem_cons_of_mem _ h))
    (List.mem_cons_of_mem _ a) (List.mem_cons_self ..))

namespace Op

def result : Op → Num → Num → Num
  | plus => Signed.Term.add
  | times => Signed.Term.mul

def origin : Op → Num → Num
  | plus => id
  | times => fun _ => .zero

def update : Op → Num → Num → Num
  | plus => fun _ w => .succ w
  | times => fun a w => .add w a

variable {o : Op}

theorem fitsResult (o : Op) (hp : width p ≤ m) (hi : width i ≤ m) :
    width (o.result p i) ≤ m := by cases o <;> exact Nat.max_le.mpr ⟨hp,hi⟩

theorem fitsOrigin (o : Op) (hp : width p ≤ m) : width (o.origin p) ≤ m := by
  cases o
  · exact hp
  · exact Nat.zero_le _

theorem fitsUpdate (o : Op) (hp : width p ≤ m) (hi : width i ≤ m) :
    width (o.update p i) ≤ m := by
  cases o
  · exact hi
  · exact Nat.max_le.mpr ⟨hi,hp⟩

theorem subResult (o : Op) (σ : Nat → Num) (p i : Num) :
    subTerm σ (o.result p i) = o.result (subTerm σ p) (subTerm σ i) := by cases o <;> rfl

def atZero (o : Op) (p : Num) (e : numEq i .zero ∈ Γ) :
    Calculation Γ (o.result p i) (o.origin p) := by
  cases o
  · exact (Calculation.add (.refl p) (.hyp e)).trans (.addZero p)
  · exact (Calculation.mul (.refl p) (.hyp e)).trans (.mulZero p)

def atSucc (o : Op) (p : Num) (e : numEq i (.succ j) ∈ Γ) :
    Calculation Γ (o.result p i) (o.update p (o.result p j)) := by
  cases o
  · exact (Calculation.add (.refl p) (.hyp e)).trans (.addSucc p j)
  · exact (Calculation.mul (.refl p) (.hyp e)).trans (.mulSucc p j)

def Construct (o : Op) := ∀ {n m x y z : Nat} {p i : Num} {Γ : Ctx},
    width p ≤ m → width i ≤ m → x < n → y < n → z < n →
    represents p x ∈ Γ → represents i y ∈ Γ → represents (o.result p i) z ∈ Γ →
    (o.rel.test x y z).neg ∈ Γ → Der n m Γ

def Supply (o : Op) := ∀ {n m x w z : Nat} {p q : Num} {Γ : Ctx},
    width p ≤ m → width q ≤ m → x < n → w < n → z < n →
    represents p x ∈ Γ → represents q w ∈ Γ → represents (o.update p q) z ∈ Γ →
    (o.step x w z).neg ∈ Γ → Der n m Γ

def plusSupply : Supply .plus := by
  intro n m x w z p q Γ _ hq _ hw hz _ b c bad
  exact fromSucc hq hw hz b c bad

def timesSupply (addition : Construct .plus) : Supply .times := by
  intro n m x w z p q Γ hp hq hx hw hz a b c bad
  exact addition hq hp hw hx hz b a c bad

def supplyStart (hp : width p ≤ m) (hx : x < n) (hz : z < n)
    (a : represents p x ∈ Γ) (c : represents (o.origin p) z ∈ Γ)
    (bad : (o.start x z).neg ∈ Γ) : Der n m Γ := by
  cases o
  · exact giveVariable hp hz hx a c bad
  · exact fromZero hz c bad

theorem fitsStart (o : Op) (hx : x < n) (hz : z < n) : (o.start x z).Fits n m := by
  cases o
  · exact fitSame hz hx
  · exact fitsVacant hz

theorem fitsStep (o : Op) (hx : x < n) (hy : y < n) (hz : z < n) :
    (o.step x y z).Fits n m := by
  cases o
  · exact fitsSucc hz hy
  · exact Relation.add.fits hy hx hz

end Op
end TimeTravelZF.Aux.Trace
