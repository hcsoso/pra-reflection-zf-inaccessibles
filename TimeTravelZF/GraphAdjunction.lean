import TimeTravelZF.GraphDomain

/-! Adjoin one object using Separation on a transitive set containing
both the old set and the object. The separating formula has only object
variables, even when the ambient deduction has number parameters. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Trace
open F Der Rows Agreement
open TimeTravelZF.Aux.Union (tail)

def either (A B : F) := (conj A.neg B.neg).neg
def added (g f p : Nat) := all ((belongsAt 0 (g+1)).iff
  (either (belongsAt 0 (f+1)) (sameAt 0 (p+1))))

variable {n m g v f p x : Nat} {Γ : Ctx}

theorem renameAdded (σ : Nat → Nat) (g f p : Nat) :
    (added g f p).rename σ = added (σ g) (σ f) (σ p) := by
  simp only [added, all, either, F.iff, imp, rename, renameBelongs, renameSameAt]
  rfl

def readAdded (hx : x < n) (h : added g f p ∈ Γ)
    (next : Der n m ((belongsAt x g).iff (either (belongsAt x f) (sameAt x p)) :: Γ)) :
    Der n m Γ := by
  unfold added at h
  apply useAll hx h
  simp only [inst, either, F.iff, imp, rename, renameBelongs, renameSameAt,
    ZF.push_zero, ZF.push_succ, id_eq]
  exact next

namespace Adjunction

def law (g v f p : Nat) := all ((mem 0 (g+1)).iff
  (conj (mem 0 (v+1)) (either (mem 0 (f+1)) (sameAt 0 (p+1)))))

theorem liftLaw (g v f p : Nat) :
    (law g v f p).lift = law (g+1) (v+1) (f+1) (p+1) := by
  simp only [law, lift, either, all, F.iff, imp, rename, renameSameAt]
  rfl

theorem moreLaw {A B : F} (h : law g v f p ∈ Γ) :
    law (g+1) (v+1) (f+1) (p+1) ∈ A :: B :: Γ.map lift := by
  rw [← liftLaw]
  exact upTwo h

def read (hx : x < n) (h : law g v f p ∈ Γ)
    (next : Der n m ((mem x g).iff (conj (mem x v) (either (mem x f) (sameAt x p))) :: Γ)) :
    Der n m Γ := by
  unfold law at h
  apply useAll hx h
  simp only [inst, F.iff, imp, either, rename, renameSameAt, ZF.push_zero, ZF.push_succ, id_eq]
  exact next

def put (hx : x < n) (h : law g v f p ∈ Γ) (outer : mem x v ∈ Γ)
    (choice : mem x f ∈ Γ ∨ sameAt x p ∈ Γ) (bad : (mem x g).neg ∈ Γ) : Der n m Γ := by
  apply read hx h
  apply unpack (List.mem_cons_self ..)
  apply split (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply split (List.mem_cons_self ..)
    · exact clash (A := mem x v) (by simp [outer]) (List.mem_cons_self ..)
    apply doubleNeg (List.mem_cons_self ..)
    apply unpack (List.mem_cons_self ..)
    by_cases e : mem x f ∈ Γ
    · exact clash (A := mem x f) (by simp [e]) (List.mem_cons_self ..)
    exact clash (A := sameAt x p) (by simp [choice.resolve_left e])
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact clash (A := (mem x g).neg) (by simp [bad]) (List.mem_cons_self ..)

def decompose (hx : x < n) (hp : p < n) (h : law g v f p ∈ Γ)
    (yes : belongsAt x g ∈ Γ) (bad : (either (belongsAt x f) (sameAt x p)).neg ∈ Γ) :
    Der n m Γ := by
  unfold either at bad
  apply doubleNeg bad
  apply unpack (List.mem_cons_self ..)
  apply openBelongs (List.mem_cons_of_mem _ (tail yes))
  apply read (x := 0) (g := g+1) (v := v+1) (f := f+1) (p := p+1) (by omega)
    (moreLaw (List.mem_cons_of_mem _ (tail h)))
  apply useIff (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply unpack (List.mem_cons_self ..)
  apply casesOr (A := mem 0 (f+1)) (B := sameAt 0 (p+1))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · exact fromWitness (u := 0) (i := x+1) (j := f+1) (by omega) (List.mem_cons_self ..)
      (by simp) (List.mem_cons_of_mem _ (tail (tail (moreDenied (List.mem_cons_self ..)))))
  · exact sameTrans (a := x+1) (b := 0) (c := p+1) (by omega) (by omega) (by omega)
      (by simp) (List.mem_cons_self ..) (List.mem_cons_of_mem _ (tail (tail
        (moreNotSame (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))

def retain (hf : f < n) (hv : v < n) (hg : g < n) (h : law g v f p ∈ Γ) (closed : closedUnderMembers v ∈ Γ)
    (old : mem f v ∈ Γ) (yes : belongsAt x f ∈ Γ) (bad : (belongsAt x g).neg ∈ Γ) :
    Der n m Γ := by
  apply openBelongs yes
  apply assertMem (i := 0) (j := v+1) (by omega) (by omega)
  · exact inside (i := f+1) (u := 0) (v := v+1) (by omega) (by omega)
      (List.mem_cons_of_mem _ (upTwo closed)) (List.mem_cons_of_mem _ (upTwo old))
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
  apply assertMem (i := 0) (j := g+1) (by omega) (by omega)
  · exact put (x := 0) (g := g+1) (v := v+1) (f := f+1) (p := p+1) (by omega)
      (tail (moreLaw h)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (Or.inl (tail (List.mem_cons_self ..))) (List.mem_cons_self ..)
  exact fromWitness (u := 0) (i := x+1) (j := g+1) (by omega) (List.mem_cons_self ..)
    (by simp) (tail (moreDenied bad))

def insert (hp : p < n) (hg : g < n) (h : law g v f p ∈ Γ) (new : mem p v ∈ Γ)
    (e : sameAt x p ∈ Γ) (bad : (belongsAt x g).neg ∈ Γ) : Der n m Γ := by
  apply assertSame hp hp (sameRefl hp (List.mem_cons_self ..))
  apply assertMem hp hg
  · exact put hp (tail h) (tail new) (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (List.mem_cons_self ..)
  exact fromWitness hp (List.mem_cons_self ..) (tail e) (tail bad)

def realize (hf : f < n) (hp : p < n) (hv : v < n) (hg : g < n) (h : law g v f p ∈ Γ)
    (closed : closedUnderMembers v ∈ Γ) (old : mem f v ∈ Γ) (new : mem p v ∈ Γ)
    (bad : (added g f p).neg ∈ Γ) : Der n m Γ := by
  unfold added at bad
  apply denyAll bad
  apply split (List.mem_cons_self ..)
  · apply denyImp (List.mem_cons_self ..)
    exact decompose (x := 0) (p := p+1) (g := g+1) (f := f+1) (v := v+1)
      (by omega) (by omega) (tail (moreLaw h)) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply denyImp (List.mem_cons_self ..)
    apply casesOr (A := belongsAt 0 (f+1)) (B := sameAt 0 (p+1)) (List.mem_cons_self ..)
    · exact retain (f := f+1) (v := v+1) (g := g+1) (p := p+1) (x := 0)
        (by omega) (by omega) (by omega) (List.mem_cons_of_mem _ (tail (moreLaw h)))
        (List.mem_cons_of_mem _ (tail (upTwo closed)))
        (List.mem_cons_of_mem _ (tail (upTwo old))) (List.mem_cons_self ..)
        (tail (List.mem_cons_self ..))
    · exact insert (p := p+1) (g := g+1) (v := v+1) (f := f+1) (x := 0)
        (by omega) (by omega) (List.mem_cons_of_mem _ (tail (moreLaw h)))
        (List.mem_cons_of_mem _ (tail (upTwo new))) (List.mem_cons_self ..)
        (tail (List.mem_cons_self ..))

def existsAdded (hf : f < n) (hp : p < n) (bad : (ex (added 0 (f+1) (p+1))).neg ∈ Γ) :
    Der n m Γ := by
  apply withEnvelope hf hp
  let Q := ZF.ObjectTranslation.atom ZF.Bisimulation.same 0 (p+2)
  have sc : Q.Scoped (n+2) := ZF.ObjectTranslation.scoped_atom ZF.Bisimulation.same_scoped
    (by omega) (by omega)
  have fit : (ZF.Formula.disj (.mem 0 (f+2)) Q).Scoped (n+2) := by
    simp only [ZF.Formula.disj, ZF.Formula.scoped_neg, ZF.Formula.scoped_conj]
    exact ⟨by simp; omega, sc⟩
  apply withSeparated (v := 0) (by omega) fit
  have e : exactMembers (test 0 (ZF.Formula.disj (.mem 0 (f+2)) Q)) = law 0 1 (f+2) (p+2) := by
    change all ((mem 0 1).iff ((conj (mem 0 1) (either (mem 0 (f+2))
      (sameAt 0 (p+2)))).rename (ZF.up Nat.succ))) = _
    simp only [either, rename, renameSameAt]
    rfl
  rw [e]
  have deny := upMem (upMem bad)
  simp only [lift, rename, renameAdded, ZF.up_zero, ZF.up_succ] at deny
  simp only [List.map_cons]
  apply instanceAt (A := added 0 (f+3) (p+3)) (Nat.succ_pos _) (tail (tail deny))
  simp only [inst, renameAdded, ZF.push_succ, id_eq]
  exact realize (f := f+2) (p := p+2) (v := 1) (g := 0)
    (by omega) (by omega) (by omega) (by omega)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by simp [lift, closedUnderMembers, all, imp, rename]; try rfl)
    (tail (List.mem_cons_self ..)) (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..)))
    (List.mem_cons_self ..)

end Adjunction

def withAdded (hf : f < n) (hp : p < n)
    (next : Der (n+1) m (added 0 (f+1) (p+1) :: Γ.map lift)) : Der n m Γ := by
  have fit : (ex (added 0 (f+1) (p+1))).Fits n m := by
    have a : (belongsAt 0 (0+1)).Fits (n+2) m := fitBelongs (by omega) (by omega)
    have b : (belongsAt 0 (f+1+1)).Fits (n+2) m := fitBelongs (by omega) (by omega)
    have c : (sameAt 0 (p+1+1)).Fits (n+2) m := fitSame (by omega) (by omega)
    simp only [added, all, either, F.iff, imp, Fits, obj, num] at a b c ⊢
    omega
  refine cut fit ?_ (Adjunction.existsAdded hf hp (List.mem_cons_self ..))
  apply witness (List.mem_cons_self ..)
  refine keep ?_ next
  intro X h
  exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun q => List.mem_cons_of_mem _ q))

end TimeTravelZF.Aux.Trace
