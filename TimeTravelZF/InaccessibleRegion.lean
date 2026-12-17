import TimeTravelZF.InaccessibleLevel
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping
namespace Machine
variable {m : Nat}

def regionTest (n : Nat) : Program 2 :=
  let p : Program 2 := .proj 1
  leP ((level n).apply₂ (leftCode.apply₁ p) (.proj 0)) (rightCode.apply₁ p)

theorem regionTestOK (n : Nat) (b : Board) (l i : Nat) :
    (regionTest n).eval (two i (pair b.code l)) = 1 ↔ decide (b.level n i ≤ l) = true := by
  simp only [regionTest,leOK,app₁,app₂,project,first₂,last₂,eval_leftCode,eval_rightCode,
    unpair_pair,levelOK,decide_eq_true_eq]

def topTest (n : Nat) : Program 2 :=
  let p : Program 2 := .proj 1
  let b := leftCode.apply₁ p
  let down := rightCode.apply₁ (leftCode.apply₁ (rightCode.apply₁ b))
  let e := pairCode.apply₂ (rightCode.apply₁ p) (.proj 0)
  andP ((roof n).apply₂ b (.proj 0)) (Lists.member.apply₂ down e)

theorem topTestOK (n : Nat) (b : Board) (x i : Nat) :
    (topTest n).eval (two i (pair b.code x)) = 1 ↔
      (b.roof n i && b.below x i) = true := by
  simp only [topTest,eval_andP,app₁,app₂,project,first₂,last₂,eval_leftCode,eval_rightCode,
    unpair_pair,eval_pairCode,roofOK,Bool.and_eq_true]
  simp only [Board.code,Game.graphCode,unpair_pair]
  exact and_congr_right fun _ => edgeTest b x i

def filterSlots (n : Nat) (test : Program 2) : Program 2 :=
  (Lists.selectBy test).apply₂ (Lists.indices.apply₁ ((width n).apply₁ (.proj 0))) pairCode

theorem filterOK (n : Nat) (test : Program 2) (b : Board) (x : Nat) (f : Nat → Bool)
    (h : ∀ i, test.eval (two i (pair b.code x)) = 1 ↔ f i = true) :
    (filterSlots n test).eval (two b.code x) =
      listCode id ((List.range (b.width n)).filter f) := by
  rw [filterSlots,app₂,app₁,app₁,project,first₂,widthOK,Lists.eval_indices,eval_pairCode]
  exact Lists.eval_selectBy _ id _ _ h _

def region (n : Nat) := filterSlots n (regionTest n)

def tops (n : Nat) := filterSlots n (topTest n)

theorem regionOK (n : Nat) (b : Board) (l : Nat) :
    (region n).eval (two b.code l) = listCode id (b.region n l) :=
  filterOK n _ b l _ (regionTestOK n b l)

theorem topsOK (n : Nat) (b : Board) (x : Nat) :
    (tops n).eval (two b.code x) = listCode id
      ((List.range (b.width n)).filter fun i => b.roof n i && b.below x i) :=
  filterOK n _ b x _ (topTestOK n b x)

def toSlot := Lists.transform pairCode
def fromSlot := Lists.transform (pairCode.apply₂ (.proj 1) (.proj 0))

theorem toSlotOK (l : List Nat) (i : Nat) :
    toSlot.eval (two (listCode id l) i) = Diagram.edges (l.map (·,i)) :=
  Lists.eval_transform _ id edgeCode (·,i) i (fun j => eval_pairCode j i) l

theorem fromSlotOK (l : List Nat) (i : Nat) :
    fromSlot.eval (two (listCode id l) i) = Diagram.edges (l.map (i,·)) := by
  apply Lists.eval_transform
  intro j
  rw [app₂,project,project,first₂,last₂,eval_pairCode]
  rfl

def upperEdges (n : Nat) : Program 2 :=
  toSlot.apply₂ (region n) ((width n).apply₁ (.proj 0))

def insertEdges (n : Nat) : Program 2 :=
  let j := (width n).apply₁ (.proj 0 : Program 2)
  nodeCode.apply₂ (pairCode.apply₂ (.proj 1) j) (fromSlot.apply₂ (tops n) j)

theorem upperOK (n : Nat) (b : Board) (l : Nat) :
    (upperEdges n).eval (two b.code l) = Diagram.edges ((b.region n l).map (·,b.width n)) := by
  rw [upperEdges,app₂,app₁,project,first₂,widthOK,regionOK,toSlotOK]

theorem insertOK (n : Nat) (b : Board) (x : Nat) :
    (insertEdges n).eval (two b.code x) = Diagram.edges ((x,b.width n) ::
      ((List.range (b.width n)).filter fun i => b.roof n i && b.below x i).map (b.width n,·)) := by
  simp only [insertEdges,app₂,app₁,project,first₂,last₂,widthOK,topsOK,fromSlotOK,eval_pairCode,
    eval_nodeCode]
  rfl

end Machine
end TimeTravelZF.Inaccessible
