import TimeTravelZF.BoundaryTITupleCompile
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Matrix
open Aux Aux.F Aux.Der Aux.Rows Aux.Replay.Numeric
open Aux.Union (tail)
open Aux.ArithTransfer
variable {n m k : Nat} {Γ : Aux.Ctx}

theorem underVar : Aux.under Signed.Term.var = Signed.Term.var := by
  funext i
  cases i <;> rfl

theorem scope (A : Signed.Formula) (ok : A.arity ≤ m) :
    (numeric Signed.Term.var A).Fits n m := by
  induction A generalizing m with
  | atom a =>
    have b (t : Num) (ht : t.arity ≤ m) :=
      termFits Signed.Term.var (m := m) (k := m) (fun _ e => e) t ht
    cases a with
    | eq s t | lt s t =>
      exact ⟨Nat.zero_le _,Nat.max_le.mpr ⟨b s (Nat.le_trans (Nat.le_max_left _ _) ok),
        b t (Nat.le_trans (Nat.le_max_right _ _) ok)⟩⟩
  | neg A ih => exact ih ok
  | conj A B ih jk =>
    have a := ih (Nat.le_trans (Nat.le_max_left _ _) ok)
    have b := jk (Nat.le_trans (Nat.le_max_right _ _) ok)
    exact ⟨Nat.max_le.mpr ⟨a.1,b.1⟩,Nat.max_le.mpr ⟨a.2,b.2⟩⟩
  | ex A ih =>
    simp only [Signed.Formula.arity] at ok
    have h := ih (m := m+1) (by omega)
    rw [numeric,underVar]
    exact ⟨h.1,Nat.sub_le_iff_le_add.mpr h.2⟩

def payload (A : Signed.Formula) (k : Nat) :=
  (leastInductive k).conj ((object k A).conj (numeric Signed.Term.var A).neg)

def rows : Nat → F → F
  | 0, B => B
  | i+1, B => (represents (.var i) i).conj (rows i B)

def objects : Nat → F → F
  | 0, B => B
  | i+1, B => (objects i B).ex

def numbers : Nat → F → F
  | 0, B => B
  | i+1, B => (numbers i B).exN

def bad (A : Signed.Formula) (k : Nat) :=
  numbers k (objects (k+1) (rows k (payload A k)))

theorem payloadFit (A : Signed.Formula) (ok : A.arity ≤ k) :
    (payload A k).Fits (k+1) k := by
  have a : (leastInductive k).Fits (k+1) k := fitsLeast (by omega)
  have b : (object k A).Fits (k+1) k :=
    embed_fits (ZF.Bisimulation.templates.preservesScope (ZF.Omega.scoped_translate A ok)) k
  have c := scope (n := k+1) A ok
  simp only [payload,F.Fits,F.obj,F.num,Nat.max_le] at a b c ⊢
  exact ⟨⟨a.1,b.1,c.1⟩,a.2,b.2,c.2⟩

theorem rowsFit {B : F} (h : B.Fits n m) (l : k ≤ n) (r : k ≤ m) :
    (rows k B).Fits n m := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have a := fitRep (i := .var k) (x := k) (m := m) (n := n) r l
    have b := ih (by omega) (by omega)
    exact ⟨Nat.max_le.mpr ⟨a.1,b.1⟩,Nat.max_le.mpr ⟨a.2,b.2⟩⟩

theorem objectsFit {B : F} (h : B.Fits (n+k) m) :
    (objects k B).Fits n m := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    have e := ih (n := n+1) (by rw [show n+1+k = n+(k+1) by omega]; exact h)
    exact ⟨Nat.sub_le_iff_le_add.mpr e.1,e.2⟩

theorem numbersFit {B : F} (h : B.Fits n (m+k)) :
    (numbers k B).Fits n m := by
  induction k generalizing m with
  | zero => exact h
  | succ k ih =>
    have e := ih (m := m+1) (by rw [show m+1+k = m+(k+1) by omega]; exact h)
    exact ⟨e.1,Nat.sub_le_iff_le_add.mpr e.2⟩

theorem fits (A : Signed.Formula) (ok : A.arity ≤ k) : (bad A k).Fits 0 0 := by
  apply numbersFit
  apply objectsFit
  simp only [Nat.zero_add]
  exact rowsFit (payloadFit A ok) (by omega) (by omega)

end TimeTravelZF.Inaccessible.Induction.Transfer.Matrix
