import TimeTravelZF.CertificateAddressCell

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.OpenCode
open Program Stopping Coding PRLogic Scan
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open Matrix (rows objects numbers)
open Rows (represents)
variable {n m k : Nat} {Γ : Ctx} {B : F}

inductive Part where | number | object | row
namespace Part
def extend : Part → Nat → F → Ctx → Ctx
  | .number, j, b, g => numbers j b :: g.map F.liftN
  | .object, j, b, g => objects j b :: g.map F.lift
  | .row, j, b, g => represents (.var j) j :: rows j b :: g
def step : Part → Nat → F → Tree → Tree
  | .number, j, b, t => .witnessN (numbers j b) t
  | .object, j, b, t => .witness (objects j b) t
  | .row, j, b, t => .unpack (represents (.var j) j) (rows j b) t
def finish (p : Part) (b : F) : Nat → Ctx → Ctx
  | 0, g => g
  | j+1, g => finish p b j (p.extend j b g)
def build (p : Part) (b : F) : Nat → Tree → Tree
  | 0, t => t
  | j+1, t => p.step j b (build p b j t)
end Part

theorem eraseCast {i j : Nat} {g : Ctx} (e : i = j) (p : Der i m g) :
    (cast (congrArg (fun a => Der a m g) e) p).erase = p.erase := by cases e; rfl
theorem eraseCastN {i j : Nat} {g : Ctx} (e : i = j) (p : Der n i g) :
    (cast (congrArg (fun a => Der n a g) e) p).erase = p.erase := by cases e; rfl

theorem openNumbers (h : numbers k B ∈ Γ)
    (f : ∀ {H : Ctx}, B ∈ H → Der n (m+k) H) :
    ∃ h' : B ∈ Part.number.finish B k Γ,
      (Matrix.openNumbers k h f).erase = Part.number.build B k (f h').erase := by
  induction k generalizing m Γ with
  | zero => exact ⟨h,rfl⟩
  | succ k ih =>
    rw [Matrix.openNumbers]
    let e : m+(k+1) = m+1+k := by omega
    have a : numbers k B ∈ Part.number.extend k B Γ := List.mem_cons_self ..
    obtain ⟨u,v⟩ := ih (m := m+1) a
      (fun {H} y => cast (congrArg (fun j => Der n j H) e) (f y))
    rw [eraseCastN e] at v
    exact ⟨u,congrArg (Tree.witnessN _) v⟩

theorem openObjects (h : objects k B ∈ Γ)
    (f : ∀ {H : Ctx}, B ∈ H → Der (n+k) m H) :
    ∃ h' : B ∈ Part.object.finish B k Γ,
      (Matrix.openObjects k h f).erase = Part.object.build B k (f h').erase := by
  induction k generalizing n Γ with
  | zero => exact ⟨h,rfl⟩
  | succ k ih =>
    rw [Matrix.openObjects]
    let e : n+(k+1) = n+1+k := by omega
    have a : objects k B ∈ Part.object.extend k B Γ := List.mem_cons_self ..
    obtain ⟨u,v⟩ := ih (n := n+1) a
      (fun {H} y => cast (congrArg (fun j => Der j m H) e) (f y))
    rw [eraseCast e] at v
    exact ⟨u,congrArg (Tree.witness _) v⟩

theorem unpackRows (h : rows k B ∈ Γ)
    (f : ∀ {H : Ctx}, B ∈ H → (∀ j < k, represents (.var j) j ∈ H) →
      (∀ C ∈ Γ, C ∈ H) → Der n m H) :
    let H := Part.row.finish B k Γ
    ∃ (b : B ∈ H) (args : ∀ j < k, represents (.var j) j ∈ H) (inc : ∀ C ∈ Γ, C ∈ H),
      (Matrix.unpackRows k h f).erase = Part.row.build B k (f b args inc).erase := by
  induction k generalizing Γ with
  | zero => exact ⟨h,fun _ l => False.elim (Nat.not_lt_zero _ l),fun _ z => z,rfl⟩
  | succ k ih =>
    rw [Matrix.unpackRows]
    let G := Part.row.extend k B Γ
    have a : rows k B ∈ G := List.mem_cons_of_mem _ (List.mem_cons_self ..)
    have extra {H : Ctx} (args : ∀ j < k, represents (.var j) j ∈ H) (inc : ∀ C ∈ G, C ∈ H) :
        ∀ j < k+1, represents (.var j) j ∈ H := by
      intro j hj
      by_cases e : j = k
      · subst j; exact inc _ (List.mem_cons_self ..)
      · exact args j (by omega)
    obtain ⟨b,ar,inc,v⟩ := ih a
      (fun y args old => f y (extra args old) (fun _ hc => old _ (Union.tail hc)))
    exact ⟨b,extra ar inc,fun _ hc => inc _ (Union.tail hc),congrArg (Tree.unpack _ _) v⟩

end TimeTravelZF.Arithmetic.Certificate.OpenCode