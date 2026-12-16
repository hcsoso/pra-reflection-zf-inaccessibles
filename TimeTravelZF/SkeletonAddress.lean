import TimeTravelZF.SkeletonCode
import TimeTravelZF.SchemaLeaves

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Skeleton
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF Quote

def emit (p : Program 2) (d : Nat) (t : Tree) (Γ : Ctx) : Program 2 :=
  let make := fun s => cellP s (instr p d t) (context p d Γ)
  match t with
  | .keep Δ l => make 1 (emit p d l Δ) (lit 0)
  | .cut A l r => make 3 (emit p d l (A :: Γ)) (emit p d r (A.neg :: Γ))
  | .unpack A C l => make 1 (emit p d l (A :: C :: Γ)) (lit 0)
  | .split A C l r => make 2 (emit p d l (A.neg :: Γ)) (emit p d r (C.neg :: Γ))
  | .doubleNeg A l => make 1 (emit p d l (A :: Γ)) (lit 0)
  | .witness A l => make 1 (emit p (d+1) l (A :: Γ.map F.lift)) (lit 0)
  | .instanceAt A i l => make 1 (emit p d l ((A.inst i).neg :: Γ)) (lit 0)
  | _ => make 0 (lit 0) (lit 0)
termination_by structural t

theorem emit_eq {p : Program 2} {ρ : Fin 2 → Nat} {B : Formula}
    (hp : p.eval ρ = B.code) (d : Nat) (t : Tree) (Γ : Ctx) (h : allowed t = true) :
    (emit p d t Γ).eval ρ = address (build B d t) (Γ.map (fill B d)) := by
  induction t generalizing d Γ <;> simp only [allowed, Bool.and_eq_true] at h <;>
    try contradiction
  all_goals try obtain ⟨hl,hr⟩ := h
  all_goals simp only [emit, eval_cellP, instr_eq hp, context_eq hp, lit, eval_constNat,
    build, address, List.map_cons, fill, lift, inst, *]

def rawP (p : Program 2) := emit p 0 raw.erase [(separation 0 dummy).neg]

theorem raw_ok {p : Program 2} {ρ : Fin 2 → Nat} {B : Formula} {n : Nat}
    (hp : p.eval ρ = B.code) (hn : 1 ≤ n) (sc : B.Scoped (n+1)) :
    Realizes ((rawP p).eval ρ) n [(separation 0 B).neg] := by
  have eq := emit_eq hp 0 raw.erase [(separation 0 dummy).neg] raw_allowed
  rw [List.map_cons, fill, root] at eq
  exact ⟨_, raw_check hn sc, Internal.Stock.noLeaves (Internal.Stock.rawPure _ _), eq⟩

def selectRaw (a : Program 2) := rawP (Schema.selectMatrix 0 2 a)

theorem selectRaw_ok {a : Program 2} {ρ : Fin 2 → Nat} {A : Formula} {k : Nat}
    (ha : a.eval ρ = A.code) (sc : A.Scoped (k+1)) :
    Realizes ((selectRaw a).eval ρ) (k+1) [(Selection.law A 0 1 2).ex.neg] := by
  have scope : (Selection.matrix A 0 2).Scoped (k+1+1) :=
    Formula.scoped_rename (ZF.Bisimulation.templates.preservesScope sc)
      (Selection.fitsSlots (i := 0) (r := 2) (k := k) (by omega) (by omega))
  have h := raw_ok (Schema.selectMatrix_eq ha 0 2) (Nat.succ_pos k) scope
  rw [separation, Selection.rawLaw] at h
  exact h

end TimeTravelZF.Aux.Replay.Numeric.Source.Skeleton
