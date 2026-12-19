import TimeTravelZF.BoundaryTIMatrixScope
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Matrix
open Aux Aux.F Aux.Der Aux.Rows Aux.Replay.Numeric
open Aux.Union (tail)
open Aux.Replay.Numeric.Internal
open Aux.ArithTransfer
variable {n m k : Nat} {Γ : Aux.Ctx}

def unpackRows (k : Nat) {B : F} {Γ : Ctx} (h : rows k B ∈ Γ)
    (next : ∀ {H : Ctx}, B ∈ H → (∀ j < k, represents (.var j) j ∈ H) →
      (∀ C ∈ Γ, C ∈ H) → Der n m H) : Der n m Γ := by
  match k with
  | 0 => exact next h (fun j hj => False.elim (Nat.not_lt_zero j hj)) (fun _ p => p)
  | k+1 =>
    refine unpack h ?_
    refine unpackRows k (B := B) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?_
    intro H yes args old
    refine next yes ?_ (fun C hc => old C (tail hc))
    intro j hj
    by_cases e : j = k
    · subst j; exact old _ (List.mem_cons_self ..)
    · exact args j (by omega)
termination_by structural k

def openObjects (k : Nat) {n : Nat} {B : F} {Γ : Ctx} (h : objects k B ∈ Γ)
    (next : ∀ {H : Ctx}, B ∈ H → Der (n+k) m H) : Der n m Γ := by
  match k with
  | 0 => exact next h
  | k+1 =>
    refine witness h (openObjects k (B := B) (List.mem_cons_self ..) ?_)
    intro H yes
    rw [show n+1+k = n+(k+1) by omega]
    exact next yes
termination_by structural k

def openNumbers (k : Nat) {m : Nat} {B : F} {Γ : Ctx} (h : numbers k B ∈ Γ)
    (next : ∀ {H : Ctx}, B ∈ H → Der n (m+k) H) : Der n m Γ := by
  match k with
  | 0 => exact next h
  | k+1 =>
    refine witnessN h (openNumbers k (B := B) (List.mem_cons_self ..) ?_)
    intro H yes
    rw [show m+1+k = m+(k+1) by omega]
    exact next yes
termination_by structural k

def derive (A : Signed.Formula) (ok : A.arity ≤ k) : Der 0 0 [bad A k] := by
  refine openNumbers k (B := objects (k+1) (rows k (payload A k))) (List.mem_cons_self ..) ?_
  intro H h
  refine openObjects (k+1) (B := rows k (payload A k)) h ?_
  intro G g
  rw [Nat.zero_add,Nat.zero_add]
  refine unpackRows k g ?_
  intro J body args _
  refine unpack body (unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?_)
  have data : Inputs (k+1) k k 0 Signed.Term.var J :=
    ⟨by omega,fun _ t => t,args⟩
  exact (formulas A).read (((data.cons _).cons _).cons _ |>.cons _) ok (Nat.lt_succ_self _)
    (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def book (A : Signed.Formula) (ok : A.arity ≤ k) : Book :=
  bookOf (bad A k) (fits A ok) (derive A ok)

def root (A : Signed.Formula) (ok : A.arity ≤ k) : TreeScan.Library.Site :=
  ⟨Aux.Replay.lower (book A ok).closed.proof [bad A k],0,0,[bad A k]⟩

theorem valid (A : Signed.Formula) (ok : A.arity ≤ k) : (root A ok).Valid :=
  TreeScan.Library.closedValid (book A ok).closed (fits A ok)

end TimeTravelZF.Inaccessible.Induction.Transfer.Matrix
