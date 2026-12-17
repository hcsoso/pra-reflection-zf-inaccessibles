import TimeTravelZF.ZeroCode
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping
namespace Zero.PR
variable {N x k len i : Nat}

/-- The first argument is the old state, the second the draw payload. -/
def drawTape : Program 2 :=
  let b := rightCode.apply₁ (.proj 0 : Program 2)
  let len := Lists.size.apply₁ (leftCode.apply₁ b)
  let counter := leftCode.apply₁ (rightCode.apply₁ (rightCode.apply₁ b))
  let x := leftCode.apply₁ (.proj 1 : Program 2)
  let k := rightCode.apply₁ (.proj 1 : Program 2)
  let desc := nodeCode.apply₂ (constNat 2 1) x
  let nil := constNat 2 0
  nodeCode.apply₂ (drawCode.apply₃ k x len)
    (ifOne counter (nodeCode.apply₂ desc nil) nil)

theorem evalDrawTape (s : Game.State) (x k : Nat) :
    drawTape.eval (two s.code (pair x k)) = tape (moves s.now x k) := by
  simp only [drawTape,app₁,app₂,app₃,project,first₂,last₂,eval_ifOne,Game.State.code,
    Game.Board.code,eval_leftCode,eval_rightCode,unpair_pair,Lists.eval_size,evalDraw,
    eval_constNat,eval_nodeCode,moves,beq_iff_eq]
  split <;> rfl

/-- The old auxiliary roof index y is unnecessary in the target trip. -/
def tripTape : Program 1 :=
  let p : Program 1 := .proj 0
  let r := rightCode.apply₁ p
  let last := rightCode.apply₁ (rightCode.apply₁ r)
  let addr := pairCode.apply₂ (leftCode.apply₁ p) (pairCode.apply₂ (leftCode.apply₁ r) last)
  nodeCode.apply₂ (nodeCode.apply₂ (constNat 1 2) addr) (constNat 1 0)

theorem evalTripTape (x z y w j : Nat) :
    tripTape.eval (Fin.cases (pair x (pair z (pair y (pair w j)))) Fin.elim0) =
      tape [.travel x z w j] := by
  simp only [tripTape,app₁,app₂,project,Fin.cases_zero,eval_leftCode,eval_rightCode,
    unpair_pair,eval_pairCode,eval_constNat,eval_nodeCode]
  rfl

def chunkCode : Program 2 :=
  let m := pred.apply₁ (.proj 1 : Program 2)
  let payload := rightCode.apply₁ m
  ifZero.apply₃ (leftCode.apply₁ m) (drawTape.apply₂ (.proj 0) payload) (tripTape.apply₁ payload)

theorem evalChunk (s : Game.State) (a : Game.Move) :
    chunkCode.eval (two s.code a.code) = tape (chunk s.now a) := by
  have dec (i j : Nat) : node i j - 1 = pair i j := rfl
  cases a <;>
    simp only [chunkCode,app₁,app₂,app₃,project,first₂,last₂,Game.Move.code,eval_pred,dec,
      eval_leftCode,eval_rightCode,unpair_pair,eval_ifZero,Nat.succ_ne_zero,↓reduceIte,chunk]
  · exact evalDrawTape _ _ _
  · exact evalTripTape _ _ _ _ _

def compose (advance : Program 3) (grow emit : Program 2) : Program 3 :=
  let prev : Program 3 := .proj 1
  let st := leftCode.apply₁ prev
  let old := rightCode.apply₁ prev
  let a : Program 3 := .proj 2
  let next := advance.apply₃ (.proj 0) st a
  pairCode.apply₂ next (grow.apply₂ old (emit.apply₂ (pred.apply₁ st) a))

def combine := compose (Replay.advance boardMoves.d boardMoves.t) Batch.extend chunkCode

def packed (s : Game.State) (l : List Move) := pair (s.code+1) (tape l)

theorem extendTape (l r : List Move) :
    Batch.extend.eval (two (tape l) (tape r)) = tape (l ++ r) := by
  rw [Batch.extend,app₂,project,project,first₂,last₂]
  simp only [tape,List.reverse_append,Lists.eval_append]

theorem unpack (advance : Program 3) (grow emit : Program 2) (N s l a : Nat) :
    (compose advance grow emit).eval (three N (pair (s+1) l) a) =
      pair (advance.eval (three N (s+1) a))
        (grow.eval (two l (emit.eval (two s a)))) := by
  simp only [compose,app₁,app₂,app₃,project,first₃,second₃,last₃,eval_leftCode,
    eval_rightCode,unpair_pair,eval_pred,Nat.add_sub_cancel,eval_pairCode]

theorem evalCombine {s t : Game.State} {a : Game.Move} (l : List Move)
    (ok : Game.step N s a = some t) :
    combine.eval (three N (packed s l) a.code) = packed t (l ++ chunk s.now a) := by
  have adv := Replay.eval_advance Batch.local_ok N (some s) a.code
  rw [Game.resume,Option.bind_some,Game.Move.decode_code,Option.bind_some,ok] at adv
  change (Replay.advance boardMoves.d boardMoves.t).eval (three N (s.code+1) a.code) =
    t.code+1 at adv
  unfold packed
  rw [combine,unpack,evalChunk,extendTape,adv]

end Zero.PR
end TimeTravelZF.Inaccessible
