import TimeTravelZF.BookOpen

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Partial
open Source.Quote Library.Encode
variable {w a b c d : Term n} {k : Nat} {xs : Fin k → Term n} {p q : Program k}
def project (d : Nat) (w t : Term n) :=
  Term.binary closeCode t (request d (Env.nums w))

theorem allKnown (ns : Term n) (t : Num) :
    read (atDepth 0 ns) t = .lit (Eval.interpret (Eval.slots ns) t) := by
  induction t with
  | var i => simp [read,atDepth,Eval.interpret]
  | zero => rfl
  | _ => simp only [read,Eval.interpret, *] <;> rfl

def known (w : Term n) (t : Num) :
    Proof Δ (.eq (project 0 w (val (num t))) (tagTerm 0 (.binary numberAt w (val (num t))))) := by
  refine (closeEq 0 _ t).eqTrans ?_
  rw [allKnown]
  exact mapTwo .nodeCode (.refl _) (Eval.frameEq _ _).symmEq

def underBinder (d : Nat) (x w : Term n) (t : Num) :
    Proof Δ (.eq (.binary fillCode (project (d+1) w (val (num t))) (request d x))
      (project d (Env.extended true w x) (val (num t)))) :=
  (openRead d x _ t).eqTrans (mapTwo closeCode (.refl _)
    (mapTwo .pairCode (.refl _) (Proof.conjRight (Env.extendEq true w x)).symmEq))

def agreeAfter (d : Nat) (x : Term n) {s t : Num}
    (same : Proof Δ (.eq (project (d+1) w (val (num s))) (project (d+1) g (val (num t))))) :
    Proof Δ (.eq (project d (Env.extended true w x) (val (num s)))
      (project d (Env.extended true g x) (val (num t)))) :=
  (underBinder d x w s).symmEq.eqTrans
    ((mapTwo fillCode same (.refl _)).eqTrans (underBinder d x g t))

def agreeValue {s t : Num}
    (same : Proof Δ (.eq (project 0 w (val (num s))) (project 0 g (val (num t))))) :
    Proof Δ (.eq (.binary numberAt w (val (num s))) (.binary numberAt g (val (num t)))) := by
  have e := (known w s).symmEq.eqTrans (same.eqTrans (known g t))
  exact (tailEq _ _).symmEq.eqTrans ((mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _))

def instanceValue {s t : Num} (u : Num)
    (same : Proof Δ (.eq (project 1 w (val (num s))) (project 1 g (val (num t)))))
    (key : Proof Δ (.eq x (.binary numberAt w (val (num u))))) :
    Proof Δ (.eq (.binary numberAt w (val (num (subTerm (ZF.push u Signed.Term.var) s))))
      (.binary numberAt (Env.extended true g x) (val (num t)))) :=
  (Eval.machineInstance s u key).eqTrans (agreeValue (agreeAfter 0 x same))
end Partial
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
