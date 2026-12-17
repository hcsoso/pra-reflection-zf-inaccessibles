import TimeTravelZF.ZeroStream
import TimeTravelZF.BatchProgram
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping

def Birth.code : Birth → Nat
  | .roof l => node 0 l
  | .insert x => node 1 x

/-- Both batches and whole histories are stored newest first. -/
def Move.code : Move → Nat
  | .draw b => node 0 (listCode Birth.code b.reverse)
  | .descend x => node 1 x
  | .travel x z t j => node 2 (pair x (pair z (pair t j)))

def tape (l : List Move) := listCode Move.code l.reverse

theorem read (l : List Move) (i : Nat) (hi : i < l.length) :
    Batch.readMove.eval (two (tape l) i) = l[i].code := by
  have lt : l.length - i - 1 < l.reverse.length := by rw [List.length_reverse]; omega
  have eq : l.reverse[l.length-i-1] = l[i] := by
    rw [List.getElem_reverse]
    congr 1
    omega
  simp only [Batch.readMove,tape,app₁,app₂,project,first₂,last₂,Lists.eval_size,List.length_reverse,
    eval_sub,eval_pred,Lists.eval_lookup,List.getElem?_eq_getElem lt,eq,Option.map_some,
    optionNatCode,Nat.add_sub_cancel]

namespace Zero.PR

def lastBase (k x len : Nat) := if k = 0 then x else len+(k-1)

theorem insertLast (k x len : Nat) :
    inserts (k+1) x len = inserts k x len ++ [.insert (lastBase k x len)] := by
  induction k generalizing x len with
  | zero => rfl
  | succ k ih =>
    have e : lastBase (k+1) x len = lastBase k len (len+1) := by
      unfold lastBase
      split <;> split <;> omega
    rw [inserts,ih,inserts,e,List.cons_append]

def baseCode : Program 3 :=
  ifZero.apply₃ (.proj 0) (.proj 1) (Program.add.apply₂ (.proj 2) (pred.apply₁ (.proj 0)))

theorem evalBase (k x len : Nat) : baseCode.eval (three k x len) = lastBase k x len := by
  simp only [baseCode,app₁,app₂,app₃,project,first₃,second₃,last₃,eval_ifZero,eval_pred,eval_add,lastBase]

def insCode : Program 3 :=
  .recNat (.zero 2) (nodeCode.apply₂
    (nodeCode.apply₂ (constNat 4 1) (baseCode.apply₃ (.proj 0) (.proj 2) (.proj 3))) (.proj 1))

theorem evalIns (k x len : Nat) :
    insCode.eval (three k x len) = listCode Birth.code (inserts k x len).reverse := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [insertLast,List.reverse_append,List.reverse_singleton,List.singleton_append,listCode_cons]
    change nodeCode.eval (two (nodeCode.eval (two 1 (baseCode.eval (three k x len))))
      (insCode.eval (three k x len))) = _
    rw [eval_nodeCode,eval_nodeCode,ih,evalBase]
    rfl

def roofsCode : Program 1 :=
  .recNat (.zero 0) (nodeCode.apply₂ (nodeCode.apply₂ (.zero 2) (.zero 2)) (.proj 1))

theorem evalRoofs (k : Nat) :
    roofsCode.eval (Fin.cases k Fin.elim0) =
      listCode Birth.code (List.replicate k (.roof 0)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,listCode_cons]
    change nodeCode.eval (two (nodeCode.eval (two 0 0))
      (roofsCode.eval (Fin.cases k Fin.elim0))) = _
    rw [eval_nodeCode,eval_nodeCode,ih]
    rfl

def drawCode : Program 3 := nodeCode.apply₂ (constNat 3 0)
  (Lists.append.apply₂ (roofsCode.apply₁ (.proj 0)) insCode)

theorem evalDraw (k x len : Nat) :
    drawCode.eval (three k x len) = (Move.draw (batch k x len)).code := by
  simp only [drawCode,app₁,app₂,project,first₃,eval_constNat,evalIns,evalRoofs,
    Lists.eval_append,eval_nodeCode,Move.code,batch,List.reverse_append,List.reverse_replicate]

end Zero.PR
end TimeTravelZF.Inaccessible
