import TimeTravelZF.BookProject

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Encode
open Source.Quote
variable {a b c d : Term n} {f h u v : Program 2}
open Travel
variable {j : Nat} {p : List Bool} {z : Site} {A : F} {Γ : Ctx}

def liveCell (k : Nat) (f h u v : Program 2) :
    Proof Δ (nonzeroTerm (val (cellP k f h u v))) :=
  liveEq (cell k (ident f) (ident h) (ident u) (ident v)).symmEq
    (liveEq (nodeEq _ _).symmEq (.succNotZero _))

def liveRaw (t : Tree) (Γ : Ctx) : Proof Δ (nonzeroTerm (raw t Γ)) := by
  cases t <;> simp only [raw,addr] <;> exact liveCell _ _ _ _ _

def accept (lt : j < 13) (path : Reach (startAt j) p z) :
    Proof Δ (provesAt rule (code z) (val (env z.gamma))) :=
  quoted (j,p) ((listed j p).mpr ⟨lt,path.mem⟩) (exactAddress path).symmEq
    (liveRaw _ _) (Stock.addressContext _ _ _ _)

def member (Γ : Ctx) (m : A ∈ Γ) :
    Proof Δ (present (val (env Γ)) (val (form A))) := by
  match Γ with
  | [] => exact False.elim (List.not_mem_nil m)
  | B :: bs =>
    have e := cons (ident (Δ := Δ) (form B)) (ident (env bs))
    refine (mapTwo .contextMember e (.refl _)).eqTrans ?_
    if h : A = B then
      subst B
      exact presentHead _ _
    else
      exact presentTail _ (member bs ((List.mem_cons.mp m).resolve_left h))
termination_by structural Γ

def presentAt (same : Proof Δ (.eq (val (env Γ)) g)) (m : A ∈ Γ)
    (e : Builds Δ (form A) a) : Proof Δ (present g a) :=
  (mapTwo .contextMember same.symmEq e.symmEq).eqTrans (member Γ m)

def subset (H : Ctx) (inc : ∀ A ∈ H, A ∈ Γ) (same : Proof Δ (.eq (val (env Γ)) g)) :
    Proof Δ (Travel.sub (val (env H)) g) := by
  match H with
  | [] => exact (mapTwo Lists.included zero (.refl _)).eqTrans (subNil _)
  | A :: rest =>
    have e := cons (ident (Δ := Δ) (form A)) (ident (env rest))
    have h := presentAt same (inc A (List.mem_cons_self ..)) (ident _)
    exact (mapTwo Lists.included e (.refl _)).eqTrans
      (subCons (Inputs.Archive.Links.memberBridge h)
        (subset rest (fun B m => inc B (List.mem_cons_of_mem A m)) same))
termination_by structural H
end Encode
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
