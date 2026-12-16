import TimeTravelZF.SourceFresh
import TimeTravelZF.ScriptStrategy

/-! A source rule reads its frame and a stack of completed premise
addresses. Split and cut consume two entries, in left-to-right order.
No other rule can inspect the stack below its own premises. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source
open Arithmetic Arithmetic.Program Coding Stopping Lowering

private def pick (i : Program 2) : List (Program 2) → Program 2
  | [] => .zero 2
  | p :: ps => ifZero.apply₃ i p (pick (pred.apply₁ i) ps)

private theorem pick_eq (ρ : Fin 2 → Nat) (i : Program 2) (ps : List (Program 2))
    (p : Program 2) (h : ps[i.eval ρ]? = some p) :
    (pick i ps).eval ρ = p.eval ρ := by
  induction ps generalizing i with
  | nil => simp at h
  | cons a ps ih =>
    rw [pick, app₃, eval_ifZero]
    cases hi : i.eval ρ with
    | zero =>
      rw [hi, List.getElem?_cons_zero] at h
      cases Option.some.inj h
      rfl
    | succ j =>
      rw [ite_eq_right (Nat.succ_ne_zero j)]
      apply ih
      rw [app₁, eval_pred, hi, Nat.add_sub_cancel]
      simpa only [hi, List.getElem?_cons_succ] using h

def codeP := leftCode.apply₁ (.proj 0 : Program 2)
def param := bodyP codeP
def gammaP := rightCode.apply₁ (rightCode.apply₁ (.proj 0 : Program 2))
def stackP : Program 2 := .proj 1
def firstP := tagP stackP
def tailP := bodyP stackP
def argsP := pairCode.apply₂ (leftCode.apply₁ param) (leftCode.apply₁ (rightCode.apply₁ param))

def which (ps : List (Program 2)) := pick (tagP codeP) ps

def input (k p n g s : Nat) := two (pair (node k p) (pair n g)) s

theorem eval_which {ps : List (Program 2)} {k : Nat} {f : Program 2}
    (h : ps[k]? = some f) (p n g s : Nat) :
    (which ps).eval (input k p n g s) = f.eval (input k p n g s) := by
  apply pick_eq
  simpa only [input, codeP, eval_tagP, app₁, project, first₂, eval_leftCode, unpair_pair,
    tag_node] using h

def leafP (f : Program 2) := nodeCode.apply₂ (f.apply₂ param gammaP) stackP
def freshP (c : Program 1) (f : Program 2) :=
  nodeCode.apply₂ (f.apply₂ (c.apply₁ gammaP) firstP) tailP
def oneP (f : Program 3) (a child : Program 2) :=
  nodeCode.apply₂ (f.apply₃ a gammaP child) tailP
def twoP (f : Program 3) (a : Program 2) :=
  let children := pairCode.apply₂ firstP (tagP tailP)
  nodeCode.apply₂ (f.apply₃ a gammaP children) (bodyP tailP)

variable (k p n g s x y : Nat)

theorem eval_leafP (f : Program 2) :
    (leafP f).eval (input k p n g s) = node (f.eval (two p g)) s := by
  simp only [leafP, input, param, codeP, gammaP, stackP, app₁, app₂, project, first₂, last₂,
    eval_leftCode, eval_rightCode, unpair_pair, eval_bodyP, body_node, eval_nodeCode]

theorem eval_freshP (c : Program 1) (f : Program 2) :
    (freshP c f).eval (input k p n g (node x s)) =
      node (f.eval (two (c.eval (Fin.cases g Fin.elim0)) x)) s := by
  simp only [freshP, input, firstP, tailP, gammaP, stackP, app₁, app₂, project, first₂, last₂,
    eval_rightCode, unpair_pair, eval_bodyP, body_node, eval_tagP, tag_node,
    eval_nodeCode]

theorem eval_oneP (f : Program 3) (a child : Program 2) :
    (oneP f a child).eval (input k p n g (node x s)) =
      let ρ := input k p n g (node x s)
      node (f.eval (three (a.eval ρ) g (child.eval ρ))) s := by
  simp only [oneP, input, tailP, gammaP, stackP, app₁, app₂, app₃, project, first₂, last₂,
    eval_rightCode, unpair_pair, eval_bodyP, body_node, eval_nodeCode]

theorem eval_twoP (f : Program 3) (a : Program 2) :
    (twoP f a).eval (input k p n g (node x (node y s))) =
      let ρ := input k p n g (node x (node y s))
      node (f.eval (three (a.eval ρ) g (pair x y))) s := by
  simp only [twoP, input, tailP, firstP, gammaP, stackP, app₁, app₂, app₃, project, first₂, last₂,
    eval_rightCode, unpair_pair, eval_bodyP, body_node, eval_tagP, tag_node, eval_pairCode,
    eval_nodeCode]

theorem eval_param : param.eval (input k p n g s) = p := by
  simp only [param, codeP, input, eval_bodyP, app₁, project, first₂, eval_leftCode,
    unpair_pair, body_node]

theorem eval_argsP (a b : Nat) :
    argsP.eval (input k (pair a (pair b p)) n g s) = pair a b := by
  simp only [argsP, app₂, app₁, eval_param, eval_pairCode, eval_leftCode, eval_rightCode,
    unpair_pair]

theorem eval_firstP : firstP.eval (input k p n g (node x s)) = x := by
  simp only [firstP, stackP, input, eval_tagP, project, last₂, tag_node]

def single := pairCode.apply₂ firstP (constNat 2 0)

theorem eval_single : single.eval (input k p n g (node x s)) = pair x 0 := by
  rw [single, app₂, eval_firstP, eval_constNat, eval_pairCode]

def headP := leftCode.apply₁ param

theorem eval_headP : headP.eval (input k (pair x p) n g s) = x := by
  rw [headP, app₁, eval_param, eval_leftCode, unpair_pair]

/-- The three nonlogical leaves receive the original payload and context.
The interpreter only needs the variable count for its scope proofs. -/
def table (T : ZF.ObjectTranslation) (reflP replaceP axP : Program 2) :=
  [leafP (clash T), leafP reflP, leafP replaceP, leafP axP,
   freshP (ctx T) freshCell, oneP (binary T 1 3) argsP single,
   twoP (binary T 2 4) argsP, oneP (unary T 6) headP firstP,
   oneP (instanceP T) argsP firstP, oneP (unary T 5) headP firstP, twoP (cut T) headP]

def combine (T : ZF.ObjectTranslation) (r e a : Program 2) := which (table T r e a)

end TimeTravelZF.Aux.Replay.Numeric.Source
