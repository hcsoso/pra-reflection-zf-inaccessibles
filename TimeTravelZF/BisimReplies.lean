import TimeTravelZF.Diagonal

/-! Read a single matching clause of a coded bisimulation.
The first coordinate always comes from the left object. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux
open F TimeTravelZF.Aux.Relation

def leftMatch (f x y : Nat) := embed (ZF.Bisimulation.forth f x y)
def rightMatch (f x y : Nat) := embed (ZF.Bisimulation.back f x y)
def replies (f x y : Nat) := conj (leftMatch f x y) (rightMatch f x y)

theorem upMem {Γ : Ctx} {A : F} (h : A ∈ Γ) : A.lift ∈ Γ.map lift :=
  List.mem_map_of_mem h

theorem upTwo {Γ : Ctx} {A B C : F} (h : A ∈ Γ) :
    A.lift ∈ B :: C :: Γ.map lift :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (upMem h))

namespace Der
variable {n m f x y u : Nat} {Γ : Ctx} {A B : F}

def openBoth (h : (A.conj B).ex ∈ Γ)
    (next : Der (n+1) m (A :: B :: Γ.map lift)) : Der n m Γ := by
  apply witness h
  apply unpack (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hx
  simp only [List.mem_cons] at hx ⊢
  exact hx.imp_right (fun q => q.imp_right Or.inr)

def openSame (h : sameAt x y ∈ Γ)
    (next : Der (n+1) m (bisimAt 0 :: entry 0 (x+1) (y+1) :: Γ.map lift)) :
    Der n m Γ := openBoth h next

def useSame (hf : f < n) (bis : bisimAt f ∈ Γ) (edge : entry f x y ∈ Γ)
    (bad : (sameAt x y).neg ∈ Γ) : Der n m Γ := by
  apply instanceAt (A := conj (bisimAt 0) (entry 0 (x+1) (y+1))) hf bad
  apply split (A := bisimAt f) (B := entry f x y) (List.mem_cons_self ..)
  · exact clash (A := bisimAt f) (by simp [bis]) (List.mem_cons_self ..)
  · exact clash (A := entry f x y) (by simp [edge]) (List.mem_cons_self ..)

def readBisim (hx : x < n) (hy : y < n) (bis : bisimAt f ∈ Γ) (edge : entry f x y ∈ Γ)
    (next : Der n m (leftMatch f x y :: rightMatch f x y :: Γ)) : Der n m Γ := by
  apply useAll (A := all (imp (entry (f+2) 1 0) (replies (f+2) 1 0))) hx bis
  apply useAll (A := imp (entry (f+1) (x+1) 0) (replies (f+1) (x+1) 0)) hy (List.mem_cons_self ..)
  apply useImp (A := entry f x y) (B := replies f x y) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ edge))
  apply unpack (A := leftMatch f x y) (B := rightMatch f x y) (List.mem_cons_self ..)
  refine keep ?_ next
  intro X h
  simp only [List.mem_cons] at h ⊢
  exact h.imp_right (fun q => q.imp_right fun r => Or.inr (Or.inr (Or.inr r)))

private def openReply {D : F} (hu : u < n) (h : (imp (mem 0 (x+1)) (ex D)).all ∈ Γ)
    (member : mem u x ∈ Γ) (shape : D.rename (ZF.up (ZF.push u id)) = conj A B)
    (next : Der (n+1) m (A :: B :: Γ.map lift)) : Der n m Γ := by
  apply useAll hu h
  simp only [inst, imp, rename, shape, ZF.push_zero, ZF.push_succ, id_eq]
  apply useImp (A := mem u x) (B := ex (conj A B)) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ member)
  apply openBoth (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hX
  simp only [List.map_cons, List.mem_cons] at hX ⊢
  exact hX.imp_right (fun q => q.imp_right fun r => Or.inr (Or.inr r))

def replyLeft (hx : x < n) (hy : y < n) (hu : u < n)
    (bis : bisimAt f ∈ Γ) (edge : entry f x y ∈ Γ) (member : mem u x ∈ Γ)
    (next : Der (n+1) m (mem 0 (y+1) :: entry (f+1) (u+1) 0 :: Γ.map lift)) :
    Der n m Γ := by
  apply readBisim hx hy bis edge
  apply openReply (D := conj (mem 0 (y+2)) (entry (f+2) 1 0))
    (A := mem 0 (y+1)) (B := entry (f+1) (u+1) 0) (x := x) hu (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)) rfl
  refine keep ?_ next
  intro X hX
  simp only [List.map_cons, List.mem_cons] at hX ⊢
  exact hX.imp_right (fun q => q.imp_right fun r => Or.inr (Or.inr r))

def replyRight (hx : x < n) (hy : y < n) (hu : u < n)
    (bis : bisimAt f ∈ Γ) (edge : entry f x y ∈ Γ) (member : mem u y ∈ Γ)
    (next : Der (n+1) m (mem 0 (x+1) :: entry (f+1) 0 (u+1) :: Γ.map lift)) :
    Der n m Γ := by
  apply readBisim hx hy bis edge
  apply openReply (D := conj (mem 0 (x+2)) (entry (f+2) 0 1))
    (A := mem 0 (x+1)) (B := entry (f+1) 0 (u+1)) (x := y) hu
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)) rfl
  refine keep ?_ next
  intro X hX
  simp only [List.map_cons, List.mem_cons] at hX ⊢
  exact hX.imp_right (fun q => q.imp_right fun r => Or.inr (Or.inr r))

end Der
end TimeTravelZF.Aux
