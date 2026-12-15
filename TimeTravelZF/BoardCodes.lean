import TimeTravelZF.Game
import TimeTravelZF.ProgramEval

set_option autoImplicit false

/-! A board code records all its fields, including both relations and the
literal histories of the individuals. The seed program builds the two initial
pages and the current board using pair and list constructors. -/

namespace TimeTravelZF.Coding

/-- Encode a list by zero for empty and a node of its first code and tail code otherwise. -/
def listCode {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => node (f a) (listCode f as)

@[simp] theorem listCode_nil {α : Type} (f : α → Nat) : listCode f [] = 0 := rfl

@[simp] theorem listCode_cons {α : Type} (f : α → Nat) (a : α) (as : List α) :
    listCode f (a :: as) = node (f a) (listCode f as) := rfl

/-- Use zero for absence and the successor of each present value. -/
def optionNatCode : Option Nat → Nat
  | none => 0
  | some n => n + 1

/-- Use zero for false and one for true. -/
def boolCode : Bool → Nat
  | false => 0
  | true => 1

/-- Encode the two endpoints of an edge in their given order. -/
def edgeCode (edge : Nat × Nat) : Nat := pair edge.1 edge.2

end TimeTravelZF.Coding

namespace TimeTravelZF.Game

open Coding

/-- Encode the roof flag, tick, credit and literal history in that order. -/
def Dot.code (d : Dot) : Nat :=
  pair (boolCode d.roof) (pair d.tick (pair d.credit (listCode id d.hist)))

/-- Encode the lists of equality and strict edges in order. -/
def graphCode (g : Dots.Graph) : Nat :=
  pair (listCode edgeCode g.same) (listCode edgeCode g.down)

/-- Encode the slots, graph, budget and pointer in that order. -/
def Board.code (b : Board) : Nat :=
  pair (listCode Dot.code b.dots)
    (pair (graphCode b.graph) (pair b.budget (optionNatCode b.pointer)))

/-- Encode the archive and current board. The state code has no option offset. -/
def State.code (s : State) : Nat :=
  pair (listCode Board.code s.archive) s.now.code

end TimeTravelZF.Game

namespace TimeTravelZF.Arithmetic.Program

open Coding
open Game

private def emptySeedBoard (N : Nat) : Board :=
  ⟨[], ⟨[], []⟩, N, none⟩

private def firstSeedDot (N : Nat) : Dot :=
  ⟨true, 0, N, []⟩

private def secondSeedDot (N : Nat) : Dot :=
  ⟨true, 1, N, [0]⟩

private def firstSeedBoard (N : Nat) : Board :=
  ⟨[firstSeedDot N], ⟨[(0, 0)], []⟩, N, none⟩

private def secondSeedBoard (N : Nat) : Board :=
  ⟨[firstSeedDot N, secondSeedDot N], ⟨[(0, 0), (1, 1)], [(0, 1)]⟩, N, none⟩

private theorem firstSeedGraph :
    Dots.Graph.saturate 1 [] [] = ⟨[(0, 0)], []⟩ := by
  simp [Dots.Graph.saturate, Dots.Graph.close, Dots.Graph.select, List.range_succ]

private theorem secondSeedGraph :
    Dots.Graph.saturate (1 + 1) [(0, 0)] [(0, 1)] = ⟨[(0, 0), (1, 1)], [(0, 1)]⟩ := by
  rw [show 1 + 1 = 2 from rfl]
  simp [Dots.Graph.saturate, Dots.Graph.close, Dots.Graph.select, List.range_succ]

private theorem firstSeedBirth (N : Nat) :
    (State.birth ⟨[], emptySeedBoard N⟩ N none) = ⟨[emptySeedBoard N], firstSeedBoard N⟩ := by
  simp only [State.birth, emptySeedBoard, firstSeedBoard, firstSeedDot, Option.isNone,
    List.length_nil, List.range_zero, List.map_nil, List.nil_append, Nat.zero_add, firstSeedGraph]

private theorem secondSeedBirth (N : Nat) :
    (State.birth ⟨[emptySeedBoard N], firstSeedBoard N⟩ N none) =
      ⟨[emptySeedBoard N, firstSeedBoard N], secondSeedBoard N⟩ := by
  simp only [State.birth, firstSeedBoard, secondSeedBoard, secondSeedDot, Option.isNone,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.map_nil, List.map_cons, List.cons_append, List.nil_append, Nat.zero_add, secondSeedGraph]

private theorem seed_shape (N : Nat) :
    Game.seed N = ⟨[emptySeedBoard N, firstSeedBoard N], secondSeedBoard N⟩ := by
  change State.birth (State.birth ⟨[], emptySeedBoard N⟩ N none) N none = _
  rw [firstSeedBirth, secondSeedBirth]

private inductive SeedExpr where
  | zero
  | one
  | parameter
  | product (a b : SeedExpr)
  | cell (a b : SeedExpr)

private def SeedExpr.value (N : Nat) : SeedExpr → Nat
  | .zero => 0
  | .one => 1
  | .parameter => N
  | .product a b => pair (a.value N) (b.value N)
  | .cell a b => node (a.value N) (b.value N)

private def SeedExpr.program : SeedExpr → Program 1
  | .zero => .zero 1
  | .one => succ.apply₁ (.zero 1)
  | .parameter => .proj 0
  | .product a b => pairCode.apply₂ a.program b.program
  | .cell a b => nodeCode.apply₂ a.program b.program

private theorem SeedExpr.eval_program (e : SeedExpr) (N : Nat) :
    e.program.eval (Fin.cases N Fin.elim0) = e.value N := by
  induction e with
  | zero | one | parameter => rfl
  | product a b ha hb => simp only [program, value, app₂, eval_pairCode, ha, hb]
  | cell a b ha hb => simp only [program, value, app₂, eval_nodeCode, ha, hb]

private def seedExpr : SeedExpr :=
  let zeroExpr := SeedExpr.zero
  let oneExpr := SeedExpr.one
  let budget := SeedExpr.parameter
  let product := SeedExpr.product
  let cell := SeedExpr.cell
  let dot0 := product oneExpr (product zeroExpr (product budget zeroExpr))
  let dot1 := product oneExpr (product oneExpr (product budget (cell zeroExpr zeroExpr)))
  let edge00 := product zeroExpr zeroExpr
  let edge11 := product oneExpr oneExpr
  let edge01 := product zeroExpr oneExpr
  let graph0 := product zeroExpr zeroExpr
  let graph1 := product (cell edge00 zeroExpr) zeroExpr
  let graph2 := product (cell edge00 (cell edge11 zeroExpr)) (cell edge01 zeroExpr)
  let board := fun dots graph ↦ product dots (product graph (product budget zeroExpr))
  let page0 := board zeroExpr graph0
  let page1 := board (cell dot0 zeroExpr) graph1
  let now := board (cell dot0 (cell dot1 zeroExpr)) graph2
  product (cell page0 (cell page1 zeroExpr)) now

/-- Build the code of the seed state with the input as each credit and budget. -/
def seedCode : Program 1 := seedExpr.program

theorem eval_seedCode (N : Nat) :
    seedCode.eval (Fin.cases N Fin.elim0) = (Game.seed N).code := by
  rw [seedCode, SeedExpr.eval_program, seed_shape]
  simp only [seedExpr, SeedExpr.value,
    Game.State.code, Game.Board.code, Game.Dot.code, Game.graphCode, emptySeedBoard,
    firstSeedBoard, secondSeedBoard, firstSeedDot, secondSeedDot, listCode_cons, listCode_nil,
    boolCode, optionNatCode, edgeCode, id_eq]

end TimeTravelZF.Arithmetic.Program
