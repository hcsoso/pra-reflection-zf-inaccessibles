import TimeTravelZF.SkeletonCheck

/-! The shape of the derivation is fixed at program construction time.
Only the numerical matrix is supplied at execution time. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Skeleton
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF Quote

def hole (p : Program 2) (i d : Nat) := Schema.atSlots (Schema.selectP i d) p

def pureP (p : Program 2) : Nat → Formula → Program 2
  | d, .eq i _ => hole p i d
  | _, .mem i j => fixed 1 (mk (lit i) (lit j))
  | d, .neg A => fixed 2 (pureP p d A)
  | d, .conj A C => fixed 3 (mk (pureP p d A) (pureP p d C))
  | d, .ex A => fixed 4 (pureP p (d+1) A)

def formP (p : Program 2) : Nat → F → Program 2
  | d, .eq i _ => TriggerKeys.embedCode.apply₁ (hole p i d)
  | d, .neg A => fixed 8 (formP p d A)
  | d, .conj A C => fixed 9 (mk (formP p d A) (formP p d C))
  | d, .ex A => fixed 10 (formP p (d+1) A)
  | d, .exN A => fixed 11 (formP p d A)
  | _, A => Quote.form A

def context (p : Program 2) (d : Nat) : Ctx → Program 2
  | [] => lit 0
  | A :: Γ => nodeCode.apply₂ (formP p d A) (context p d Γ)

def instr (p : Program 2) (d : Nat) : Tree → Program 2
  | .clash A => fixed 0 (formP p d A)
  | .keep Δ _ => fixed 1 (context p d Δ)
  | .cut A _ _ => fixed 2 (formP p d A)
  | .unpack A C _ => fixed 3 (mk (formP p d A) (formP p d C))
  | .split A C _ _ => fixed 4 (mk (formP p d A) (formP p d C))
  | .doubleNeg A _ => fixed 5 (formP p d A)
  | .witness A _ => fixed 6 (formP p (d+1) A)
  | .instanceAt A i _ => fixed 7 (mk (formP p (d+1) A) (lit i))
  | .insertFailures i b C => fixed 18 (mk (lit i) (mk (lit b) (pureP p (d+1) C)))
  | t => Quote.op t

variable {p : Program 2} {ρ : Fin 2 → Nat} {B : Formula} (hp : p.eval ρ = B.code)
include hp

theorem hole_eq (i d : Nat) : (hole p i d).eval ρ = (B.rename (Selection.slots i d)).code :=
  Schema.atSlots_eq (Schema.select_eq i d) hp

theorem pure_eq (d : Nat) (A : Formula) :
    (pureP p d A).eval ρ = (plug B d A).code := by
  induction A generalizing d <;> simp only [pureP, plug, hole_eq hp, fixed, mk, lit, app₂,
    eval_nodeCode, eval_pairCode, eval_constNat, Formula.code, *]

theorem form_eq (d : Nat) (A : F) :
    (formP p d A).eval ρ = formulaCode (fill B d A) := by
  induction A generalizing d <;> simp only [formP, fill, hole_eq hp, fixed, mk, app₂, app₁,
    TriggerKeys.eval_embedCode, eval_form, eval_nodeCode, eval_pairCode, eval_constNat,
    formulaCode, *]

theorem context_eq (d : Nat) (Γ : Ctx) :
    (context p d Γ).eval ρ = listCode formulaCode (Γ.map (fill B d)) := by
  induction Γ <;> simp only [context, List.map_nil, List.map_cons, lit, app₂, form_eq hp,
    eval_constNat, eval_nodeCode, listCode_nil, listCode_cons, *]

theorem instr_eq (d : Nat) (t : Tree) :
    (instr p d t).eval ρ = instruction (build B d t) := by
  cases t <;> simp only [instr, build, fixed, lit, mk, app₂, eval_constNat, eval_pairCode,
    eval_nodeCode, eval_op, context_eq hp, form_eq hp, pure_eq hp, instruction]

end TimeTravelZF.Aux.Replay.Numeric.Source.Skeleton
