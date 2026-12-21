import TimeTravelZF.CertificateMixedStored

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.PathFold
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel (pair fst snd)
open TreeScan.Travel.Inputs (Test.correct)
open TreeScan.Travel.Agreement.ProofTree
variable {n : Nat} {Δ : List (Formula n)} {H r d p a b x y z i : Term n}



open PRA.Specialize (closed termComp formulaComp)
open TreeScan.Travel.Inputs
namespace Packed
variable {c t : Term n}

namespace Vector
variable {m j : Nat}
set_option maxHeartbeats 1800000


namespace Archive
variable {k : Nat} {u : Fin 23 → Term n} {v : Fin 27 → Term n} {q : Fin 4 → Term n}

/-- Retain the first 23 service fields. Append the owner, original formula,
archived value and pointer. The measure and scope projections are unchanged. -/
def extend (u : Fin 23 → Term n) (q : Fin 4 → Term n) (j : Fin 27) :=
  if h : j.val < 23 then u ⟨j.val,h⟩ else q ⟨j.val - 23,by omega⟩

def initial (v : Fin 27 → Term n) (j : Fin 23) := v ⟨j.val,by omega⟩
def extra (v : Fin 27 → Term n) (j : Fin 4) := v ⟨23+j.val,by omega⟩
def packet (owner orig x c : Term n) : Fin 4 → Term n :=
  Fin.cases owner (Fin.cases orig (Fin.cases x (Fin.cases c Fin.elim0)))

theorem startEq (u : Fin 23 → Term n) (q : Fin 4 → Term n) : initial (extend u q) = u := by
  funext i
  simp only [initial,extend,dite_eq_left i.isLt]

theorem extraEq (u : Fin 23 → Term n) (q : Fin 4 → Term n) : extra (extend u q) = q := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)))) i

theorem subExtend (σ : Fin n → Term m) (u : Fin 23 → Term n) (q : Fin 4 → Term n) :
    (fun j => (extend u q j).subst σ) =
      extend (fun j => (u j).subst σ) (fun j => (q j).subst σ) := by
  funext j
  unfold extend
  split <;> rfl

theorem subPacket (σ : Fin n → Term m) (r a x c : Term n) :
    (fun j => (packet r a x c j).subst σ) =
      packet (r.subst σ) (a.subst σ) (x.subst σ) (c.subst σ) := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)))) i

def restore {Ξ : List (Formula 2)} {x a : Term 2}
    (root : Proof Ξ (.eq (.var 0) (fst x))) (e : Proof Ξ (.eq (Table.subject x) a)) :
    let v := read x 27
    Equal Ξ v (extend (layout (.var 0) a (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
      (bank (initial v)) (tail (initial v))) (packet (v 23) (v 24) (v 25) (v 26))) := by
  intro v j
  refine Fin.cases root.symmEq (fun j => ?_) j
  refine Fin.cases e (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  exact Fin.elim0 j

def cost := programFor (.var (n := 27) 1)
def columns := programFor (.var (n := 27) 2)

def smaller (x : Term n) (v : Fin 27 → Term n)
    (h : Proof Δ (lower (read x 27 1) (.unary .succ (v 1)))) :
    Proof Δ (lower (.unary cost x) (.unary .succ (.unary cost (pack v)))) :=
  TreeScan.replaceBound (project (.var (n := 27) 1) x).symmEq
    (mapOne .succ (recover (.var 1) v).symmEq) h

end Archive
end Vector
end Packed
end TimeTravelZF.Arithmetic.Certificate.PathFold