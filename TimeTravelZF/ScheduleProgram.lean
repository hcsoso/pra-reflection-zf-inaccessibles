import TimeTravelZF.IterationProgram
import TimeTravelZF.BatchProgram
import TimeTravelZF.ReplayComplete

/-! The numerical driver takes a program initializing the annotation
and a local emitter. It computes the board and tape itself. Correctness
is only needed on accepted scripts at a sufficient budget. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Stopping Coding Game Prefixes
open Arithmetic.Program Arithmetic.Program.Batch

def pack (h : List Move) (s : State) (a : Nat) := pair (tape h) (pair (s.code+1) a)

def init (boot : Program 2) : Program 2 :=
  pairCode.apply₂ (.zero 2) (pairCode.apply₂ (succ.apply₁ (seedCode.apply₁ (.proj 0))) boot)

def updateWith (join : Program 2) (runBatch : Program 3) : Program 3 :=
  let N : Program 3 := .proj 0
  let z : Program 3 := .proj 1
  let out : Program 3 := .proj 2
  let past := leftCode.apply₁ z
  let board := leftCode.apply₁ (rightCode.apply₁ z)
  let batch := leftCode.apply₁ out
  pairCode.apply₂ (join.apply₂ past batch)
    (pairCode.apply₂ (runBatch.apply₃ N board batch) (rightCode.apply₁ out))

def update := updateWith extend runBlock

def advance (emit : Program 3) : Program 3 :=
  update.apply₃ (.proj 0) (.proj 2) emit

def stagesCode (boot : Program 2) (emit : Program 3) : Program 3 :=
  Iteration.stages (init boot) (advance emit)

def schedule (boot : Program 2) (emit : Program 3) : Program 3 :=
  let z := (stagesCode boot emit).apply₃ (succ.apply₁ (.proj 2)) (.proj 0) (.proj 1)
  readMove.apply₂ (leftCode.apply₁ z) (.proj 2)

private theorem atSucc (x : Nat) : succ.eval (Fin.cases x Fin.elim0) = x+1 := rfl
private theorem atZero (N p : Nat) : (Program.zero 2).eval (two N p) = 0 := rfl

theorem eval_init (boot : Program 2) (N p : Nat) :
    (init boot).eval (two N p) = pack [] (seed N) (boot.eval (two N p)) := by
  have join (a b : Program 2) (x y : Nat) (ha : a.eval (two N p) = x)
      (hb : b.eval (two N p) = y) :
      (pairCode.apply₂ a b).eval (two N p) = pair x y :=
    (app₂ _ _ _ _).trans ((eval_pairCode _ _).trans ((congrArg (fun z => pair z _) ha).trans (congrArg (pair x) hb)))
  have seedEval : (seedCode.apply₁ (.proj 0 : Program 2)).eval (two N p) = (seed N).code :=
    (app₁ _ _ _).trans (eval_seedCode N)
  exact join (.zero 2) _ 0 _ (atZero N p)
    (join (succ.apply₁ (seedCode.apply₁ (.proj 0))) boot _ _ (congrArg Nat.succ seedEval) rfl)

theorem eval_update {N a b : Nat} {s u : State} (h batch : List Move)
    (ok : run N s batch = some u) :
    update.eval (three N (pack h s a) (pair (tape batch) b)) = pack (h ++ batch) u b := by
  have generic (join : Program 2) (runBatch : Program 3) (x y z w : Nat) :
      (updateWith join runBatch).eval (three N (pair x (pair y a)) (pair z w)) =
      pair (join.eval (two x z)) (pair (runBatch.eval (three N y z)) w) := by
    simp only [updateWith,app₃,app₂,app₁,project,first₃,second₃,last₃,
      eval_leftCode,eval_rightCode,unpair_pair,eval_pairCode]
  refine (generic extend runBlock (tape h) (s.code+1) (tape batch) b).trans ?_
  rw [eval_extend,eval_runBlock,ok]
  rfl

structure Local (boot : Program 2) (emit : Program 3) (ann : Config → Nat)
    (N p : Nat) (d : Tree) : Prop where
  initial : boot.eval (two N p) = ann (initialConfig N d)
  output : ∀ z u batch, StateOK (cutTable d) (Least.tests N) N z →
    block handler (cutTable d) N z = some u → u.history = z.history ++ batch →
    emit.eval (three N p (pack z.history z.board (ann z))) = pair (tape batch) (ann u)

variable {boot : Program 2} {emit : Program 3} {ann : Config → Nat} {N p : Nat} {d : Tree}

theorem eval_stages (prog : ProgramOK (cutTable d) N)
    (start : StateOK (cutTable d) (Least.tests N) N (initialConfig N d))
    (impl : Local boot emit ann N p d) (i : Nat) :
    let z := iterate handler d N i
    (stagesCode boot emit).eval (three i N p) = pack z.history z.board (ann z) := by
  induction i with
  | zero =>
    rw [stagesCode,Iteration.eval_zero,eval_init,impl.initial]
    rfl
  | succ i ih =>
    have h := (stages prog start (replay_progress prog) i).1
    obtain ⟨u,out,good,⟨batch,_,extension⟩,_⟩ :=
      block_progress prog h (replay_progress prog _ h)
    have exec := impl.output _ _ _ h out extension
    have portion := good.play
    rw [extension,run_append,h.play] at portion
    have runOK : run N (iterate handler d N i).board batch = some u.board := portion
    have eq : iterate handler d N (i+1) = u := by rw [iterate,out]; rfl
    dsimp only at ih ⊢
    unfold stagesCode at ih ⊢
    have step (z : Nat) : (advance emit).eval (three N p z) =
        update.eval (three N z (emit.eval (three N p z))) := app₃ _ _ _ _ _
    rw [eq,Iteration.eval_succ,ih,step,exec,extension]
    exact eval_update _ _ runOK

theorem eval_schedule (ok : Program.refuteZF.eval (Fin.cases p Fin.elim0) = 1)
    (code : compiled p = some d) (bound : cutBudget d ≤ N)
    (impl : Local boot emit ann N p d) (i : Nat) :
    (schedule boot emit).eval (three N p i) = (strategy N p i).code := by
  obtain ⟨t,read,initOK⟩ := compiled_start p ok
  cases Option.some.inj (read.symm.trans code)
  obtain ⟨_,prog,start⟩ := initOK N bound
  have eq := eval_stages prog (start _) impl (i+1)
  have len := (stages prog (start _) (replay_progress prog) (i+1)).2.1
  have pick (r : Program 2) (f : Program 3) :
      (r.apply₂ (leftCode.apply₁ (f.apply₃ (succ.apply₁ (.proj 2)) (.proj 0) (.proj 1)))
        (.proj 2)).eval (three N p i) =
      r.eval (two (unpair (f.eval (three (i+1) N p))).1 i) := by
    simp only [app₂,app₁,app₃,project,first₃,second₃,last₃,atSucc,eval_leftCode]
  refine (pick readMove (stagesCode boot emit)).trans ?_
  dsimp only at eq
  rw [eq,pack,unpair_pair,eval_readMove _ _ len]
  simp only [strategy,stream,read,proposed,List.getElem?_eq_getElem len,Option.getD_some]

end TimeTravelZF.Aux.Replay.Numeric
