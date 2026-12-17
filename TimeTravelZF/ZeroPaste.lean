import TimeTravelZF.ZeroDraw
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Zero
open Game (companion companion_iff)
variable {N i j x z : Nat} {a b : List Game.Dot} {g f : Dots.Edges}
variable {k m d : Game.Dot}
variable {p q : Game.Board} {s : Game.State} {t : State}

variable {v : Game.Dot}

theorem shift (i : Nat) : right 0 i = (i + ·) := by
  funext j
  simp [right]

theorem shiftEdges (i : Nat) (g : Dots.Edges) : edgesAt 0 i g = Game.shiftEdges i g := by
  simp only [edgesAt,shift,Game.shiftEdges]

theorem carry (i : Nat) (pos : 0 < k.credit) :
    Dot.carry 0 i ((raiseDot k).credit-1) ∘ raiseDot =
      raiseDot ∘ Game.Dot.carry i (k.credit-1) := by
  funext d
  have eq : min (d.credit+1) k.credit = min d.credit (k.credit-1)+1 := by omega
  simp [Dot.carry,raiseDot,Game.Dot.carry,shift,eq]

theorem glueEq (p q : Game.Board) (g f : Dots.Edges) (k m v : Game.Dot) (j : Nat) :
    glue 0 (board p g) (board q f) (raiseDot k) (raiseDot m) (raiseDot v) j =
      p.graph.same ++ Game.shiftEdges p.dots.length q.graph.same ++
        v.hist.zip (k.hist.map (p.dots.length + ·)) ++
        (((List.range p.dots.length).zip m.hist).filter fun (i,_) => p.below i j).map
          (fun (i,y) => (i,p.dots.length+y)) := by
  simp only [glue,width,shiftEdges,shift]
  simp only [board,List.length_map]
  rfl

theorem bridgeEq (p q : Game.Board) (g f : Dots.Edges) (z : Nat) :
    bridges 0 (board p g) (board q f) z =
      (List.range p.dots.length).map (·,p.dots.length+z) := by
  simp only [bridges,level,region,shift]
  simp only [board,List.length_map]

theorem pasteEq (p q : Game.Board) (g f : Dots.Edges) (k m v : Game.Dot) (j z : Nat)
    (pos : 0 < k.credit) :
    paste 0 (board p g) (board q f) (raiseDot k) (raiseDot m) (raiseDot v) j z =
      board (Game.paste p q k m v j z) (g ++ edgesAt 0 p.dots.length f) := by
  let b := {p with dots := p.dots ++ q.dots.map (Game.Dot.carry p.dots.length (k.credit-1))}
  have eq :
      {board p g with
        dots := (board p g).dots ++ (board q f).dots.map
          (Dot.carry 0 (board p g).dots.length ((raiseDot k).credit-1))
        marks := g ++ edgesAt 0 (board p g).dots.length f} =
        board b (g ++ edgesAt 0 p.dots.length f) := by
    simp only [board,b,List.map_append,List.length_map,List.map_map,carry _ pos]
  unfold paste
  rw [glueEq,bridgeEq]
  change Board.close {board p g with
      dots := (board p g).dots ++ (board q f).dots.map
        (Dot.carry 0 (board p g).dots.length ((raiseDot k).credit-1))
      marks := g ++ edgesAt 0 (board p g).dots.length f} 0 _ _ = _
  rw [eq,close]
  simp only [b,board,List.length_append,List.length_map,shiftEdges]
  rfl

end TimeTravelZF.Inaccessible.Zero
