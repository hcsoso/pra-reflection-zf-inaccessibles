import TimeTravelZF.ZeroPaste
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Zero
open Game (companion companion_iff)
variable {N i j x z : Nat} {a b : List Game.Dot} {g f : Dots.Edges}
variable {k m d : Game.Dot}
variable {p q : Game.Board} {s : Game.State} {t : State}

theorem Match.trip (h : Match s t) (recOK : s.Recorded) {y w : Nat} {v : Game.State}
    (ok : Game.trip N s x z y w j = some v) :
    ∃ u, travel 0 (N+1) t x z w j = some u ∧ Match v u := by
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp ok
  simp only [Game.tripBoard,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hb
  obtain ⟨key,hk,upper,hz,first,_,mark,hm,_,pair,p,hp,pivot,hv,image,atj,_,test,rfl⟩ := hb
  have pairs := checked pair
  simp only [Bool.and_eq_true] at pairs
  have roof := ((companion_iff _ _ _).mp pairs.2).1
  obtain ⟨pos,full,same⟩ := checked test
  obtain ⟨g,cg,eq⟩ := h.live
  obtain ⟨f,cf,page⟩ := h.saved hp
  have edge := cg.marked hk hz pairs.1.1
  have hist := recOK.now.image (List.mem_of_getElem? hm) hp
  obtain ⟨a,d,ha,hd,tick⟩ := hist.coord atj
  rw [hv] at ha
  cases ha
  have label := tick.symm.trans (recOK.now.tick_same hd hk same)
  let u := paste 0 (board p f) (board s.now g) (raiseDot key) (raiseDot mark) (raiseDot pivot) j z
  refine ⟨⟨t.pages,u⟩,?_,⟨⟨_,cf.paste cg (key.credit-1),pasteEq _ _ _ _ _ _ _ _ _ pos⟩,
    h.size,h.saved⟩⟩
  have edge' : (x,z) ∈ (board s.now g).marks := edge
  have same' : (board s.now g).same image x = true := same
  have r : (raiseDot mark).roof = true := roof
  have coord : (raiseDot mark).hist[j]? = some image := atj
  have page' : t.pages[(raiseDot mark).tick]? = some (board p f) := page
  have final : 0 < (raiseDot key).credit ∧ (raiseDot pivot).credit = N+1 ∧
      (board s.now g).same image x = true ∧ (raiseDot pivot).tick = (raiseDot key).tick :=
    ⟨Nat.succ_pos _,congrArg Nat.succ full,same',label⟩
  simp [travel,eq,guard,edge',lookup g hk,lookup g hm,r,page',lookup f hv,coord,final,u]

end TimeTravelZF.Inaccessible.Zero
