import TimeTravelZF.ZeroCompose
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping
namespace Zero.PR
variable {N x k len i : Nat}

open Prefixes

def fixedBatch : List Birth → Program 2
  | [] => constNat 2 0
  | d :: ds => nodeCode.apply₂ (constNat 2 d.code) (fixedBatch ds)

theorem evalFixed (l : List Birth) (ρ : Fin 2 → Nat) :
    (fixedBatch l).eval ρ = listCode Birth.code l := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    rw [fixedBatch,app₂,eval_constNat,ih,eval_nodeCode]
    rfl

def beginWith (seed : Program 1) (l : List Birth) : Program 2 :=
  let nil := constNat 2 0
  let head := nodeCode.apply₂ nil (fixedBatch l.reverse)
  pairCode.apply₂ (Program.succ.apply₁ (seed.apply₁ (.proj 0))) (nodeCode.apply₂ head nil)

def start := beginWith seedCode [.roof 0,.roof 0]

theorem evalBegin (seed : Program 1) (l : List Birth) (N p : Nat) :
    (beginWith seed l).eval (two N p) =
    pair (seed.eval (Fin.cases N Fin.elim0)+1) (tape [.draw l]) := by
  simp only [beginWith,app₁,app₂,project,first₂,eval_constNat,evalFixed,eval_nodeCode,eval_pairCode]
  rfl

theorem evalStart (N p : Nat) : start.eval (two N p) = packed (Game.seed N) [initial] := by
  rw [start,evalBegin,eval_seedCode]
  rfl

def iterate (b : Program 2) (c f : Program 3) : Program 3 :=
  .recNat b (c.apply₃ (.proj 2) (.proj 1) (f.apply₃ (.proj 2) (.proj 3) (.proj 0)))

theorem stageSucc (b : Program 2) (c f : Program 3) (i N p : Nat) :
    (iterate b c f).eval (three (i+1) N p) =
      c.eval (three N ((iterate b c f).eval (three i N p)) (f.eval (three N p i))) := rfl

def stage := iterate start combine

theorem snoc {s t : Game.State} {l : List Game.Move} (ok : Game.run N s l = some t)
    (a : Game.Move) : encode N s (l ++ [a]) = encode N s l ++ chunk t.now a := by
  induction l generalizing s with
  | nil => cases ok; simp [encode]
  | cons m l ih =>
    obtain ⟨u,hu,ht⟩ := Option.bind_eq_some_iff.mp ok
    simp only [List.cons_append,encode,hu,Option.getD_some,ih ht,List.append_assoc]

def source (f : Program 3) (N p i : Nat) : Game.Move :=
  (Game.Move.decode (f.eval (three N p i))).getD (.draw 0 0)

/-- The successful coded prefix determines every source move that is read. -/
theorem stagesAux (b : Program 2) (c : Program 3)
    (base : ∀ N p, b.eval (two N p) = packed (Game.seed N) [initial])
    (next : ∀ {N : Nat} {s t : Game.State} {a : Game.Move} (l : List Move),
      Game.step N s a = some t →
      c.eval (three N (packed s l) a.code) = packed t (l ++ chunk s.now a))
    {f : Program 3} {p : Nat} {l : List Game.Move} {s : Game.State}
    (code : Game.decodeHistory ((history .nodeCode f).eval (three i N p)) = some l)
    (ok : Game.run N (Game.seed N) l = some s) :
    l = first (source f N p) i ∧
      (iterate b c f).eval (three i N p) = packed s (translate N l) := by
  induction i generalizing l s with
  | zero =>
    change some [] = some l at code
    cases code
    cases ok
    exact ⟨rfl,base N p⟩
  | succ i ih =>
    rw [history_succ,eval_nodeCode,Game.decode_node] at code
    obtain ⟨r,hr,rest⟩ := Option.bind_eq_some_iff.mp code
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp rest
    rw [Game.run_append] at ok
    obtain ⟨u,hu,last⟩ := Option.bind_eq_some_iff.mp ok
    have step : Game.step N u a = some s := by
      rw [Game.run] at last
      cases e : Game.step N u a <;> rw [e] at last <;> exact last
    obtain ⟨order,prev⟩ := ih hr hu
    constructor
    · have val : source f N p i = a := by rw [source,ha]; rfl
      rw [order]
      simp only [first,List.range_succ,List.map_append,List.map_cons,List.map_nil,val]
    · rw [stageSucc,prev,← Game.Move.decode_some.mp ha,next _ step]
      simp only [translate,snoc hu,List.cons_append]

theorem stages {f : Program 3} {p : Nat} {l : List Game.Move} {s : Game.State}
    (code : Game.decodeHistory ((history .nodeCode f).eval (three i N p)) = some l)
    (ok : Game.run N (Game.seed N) l = some s) :
    l = first (source f N p) i ∧
      (stage f).eval (three i N p) = packed s (translate N l) :=
  stagesAux start combine evalStart evalCombine code ok

end Zero.PR
end TimeTravelZF.Inaccessible
