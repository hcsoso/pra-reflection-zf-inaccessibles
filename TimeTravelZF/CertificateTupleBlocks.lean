import TimeTravelZF.CertificateMatrixBody

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.TupleCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer TreeScan
open TreeScan.Library.Encode (val)
open TreeScan.Travel.Inputs
open DenialCode (tagged taggedEq paired pairedEq tagCode pairCodeOf tagEq joinEq)
open Script.Counter (matrixCode block bindRev omegaCode)

def Reverse (xs : List (Term n)) := xs.map term = (Target.vars xs.length).reverse
theorem canonical (m : Nat) : Reverse (Reflection.variables m).reverse := by
  unfold Reverse
  rw [List.map_reverse,Target.variablesCode,List.length_reverse]
  simp only [Reflection.variables,List.length_ofFn]

theorem view {i : Term n} {xs : List (Term n)} (h : Reverse (i :: xs)) :
    term i = node 0 (xs.length+1) ∧ Reverse xs := by
  unfold Reverse at *
  simp only [List.map_cons,List.length_cons,Target.vars,List.range_succ,List.map_append,
    List.map_nil,List.reverse_append,List.reverse_singleton,List.singleton_append,
    List.cons.injEq] at h
  exact h

def frame (i b : Term n) := block (.unary numeralZF i) b
def layer := Test.term (Pattern.expr (Term.var (n := 2)) (frame (.var 0) (.var 1)))
theorem layerEq (i b : Term n) :
    layer.eval (two (term i) (term b)) = term (frame i b) := by
  let τ : Fin 2 → Term n := Fin.cases i (Fin.cases b Fin.elim0)
  refine (Pattern.exprEval _ _ τ ?_ (frame (.var 0) (.var 1))).trans ?_
  · intro j
    exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) j
  · simp only [frame,block,existsCode,sourceJoin,joinCode,tagTerm,Term.subst_binary,
      Term.subst_unary,Pattern.substNum,Term.subst]
    rfl

def variableAt {r : Nat} (x : Program r) := nodeCode.apply₂ (.zero r) x
def stepFor (u : Program 2) := u.apply₂ (variableAt (succ.apply₁ (.proj 0 : Program 3))) (.proj 1)
def blocks := Program.recNat (.proj 0 : Program 1) (stepFor layer)
theorem stepEval (u : Program 2) (j p b : Nat) :
    (stepFor u).eval (three j p b) = u.eval (two (node 0 (j+1)) p) := by
  rw [stepFor,app₂,variableAt,app₂,eval_nodeCode,app₁,project,first₃,project,second₃]
  rfl
theorem recNext (u : Program 3) (b j : Nat) :
    (Program.recNat (.proj 0 : Program 1) u).eval (two (j+1) b) =
      u.eval (three j ((Program.recNat (.proj 0 : Program 1) u).eval (two j b)) b) := rfl
theorem blocksStep (b j : Nat) :
    blocks.eval (two (j+1) b) =
      layer.eval (two (node 0 (j+1)) (blocks.eval (two j b))) := by
  exact (recNext (stepFor layer) b j).trans (stepEval layer j _ b)

theorem blocksEq (a : Term n) (xs : List (Term n)) (h : Reverse xs) :
    blocks.eval (two xs.length (term a)) = term (bindRev a xs) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.length_cons,blocksStep,← (view h).1,ih (view h).2,layerEq]
    rfl

def tail := blocks.apply₂ (.proj 0) MatrixCode.body
theorem tailEq (m : Nat) (A : Signed.Formula) :
    tail.eval (two m A.code) = term (Tuple.tail A (Reflection.variables m)) := by
  have h := blocksEq (Tuple.body A (Reflection.variables m)) _ (canonical m)
  rw [List.length_reverse] at h
  simp only [Reflection.variables,List.length_ofFn] at h
  rw [tail,app₂,project,first₂,MatrixCode.bodyEq m (m+1)]
  unfold Tuple.body at h
  simp only [List.length_ofFn] at h
  simpa only [Tuple.tail,Tuple.body,Reflection.variables,List.length_ofFn] using h

end TimeTravelZF.Arithmetic.Certificate.TupleCode