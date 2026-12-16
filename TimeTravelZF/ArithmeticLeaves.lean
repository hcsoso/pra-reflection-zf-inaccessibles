import TimeTravelZF.ConstructorRows

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Stock

/-- Keep the actual calculation proof, including its intermediate terms.
Only the lookup key forgets it. -/
structure Entry where
  tree : Tree
  ctx : Ctx

def arithmetic : Tree → Bool
  | .calculate .. | .nonzero .. | .rowEq .. => true
  | _ => false

def collect : Tree → Ctx → List Entry
  | .keep g t, _ => collect t g
  | .cut a l r, g => collect l (a :: g) ++ collect r (a.neg :: g)
  | .unpack a b t, g => collect t (a :: b :: g)
  | .split a b l r, g => collect l (a.neg :: g) ++ collect r (b.neg :: g)
  | .doubleNeg a t, g => collect t (a :: g)
  | .witness a t, g => collect t (a :: g.map F.lift)
  | .instanceAt a i t, g => collect t ((a.inst i).neg :: g)
  | .witnessN a t, g => collect t (a :: g.map F.liftN)
  | .instanceN a u t, g => collect t ((a.instN u).neg :: g)
  | t, g => if arithmetic t then [⟨t,g⟩] else []

def Entry.valid (e : Entry) :=
  arithmetic e.tree = true ∧ ∀ i j, e.tree.check i j e.ctx = true

def Valid (es : List Entry) := ∀ e ∈ es, e.valid

theorem append {xs ys : List Entry} (l : Valid xs) (r : Valid ys) : Valid (xs ++ ys) := by
  intro e h
  exact (List.mem_append.mp h).elim (l e) (r e)

theorem collectValid {t : Tree} {i j : Nat} {g : Ctx} (ok : t.check i j g = true) :
    Valid (collect t g) := by
  induction t generalizing i j g <;>
    simp only [Tree.check,Bool.and_eq_true] at ok <;> simp only [collect,arithmetic]
  case keep ih => exact ih ok.2
  case cut ih jh => exact append (ih ok.1.2) (jh ok.2)
  case unpack ih => exact ih ok.2
  case split ih jh => exact append (ih ok.1.2) (jh ok.2)
  case doubleNeg ih => exact ih ok.2
  case witness ih => exact ih ok.2
  case instanceAt ih => exact ih ok.2
  case witnessN ih => exact ih ok.2
  case instanceN ih => exact ih ok.2
  all_goals simp [Valid,Entry.valid,arithmetic,Tree.check,ok]

/-- Lowering may interchange the order of sibling proofs. The inserted
cuts and weakenings never change an arithmetic leaf's own context. -/
theorem lowerMem (e : Entry) (t : Tree) (g : Ctx) :
    e ∈ collect (Replay.lower t g) g ↔ e ∈ collect t g := by
  induction t generalizing g <;>
    simp [Replay.lower,collect,arithmetic, *, or_comm]

def Covered (es : List Entry) (t : Tree) (g : Ctx) :=
  ∀ e ∈ collect t g, e ∈ es

theorem lowerCovered (es : List Entry) (t : Tree) (g : Ctx) :
    Covered es (Replay.lower t g) g ↔ Covered es t g := by
  simp only [Covered,lowerMem]

def closedEntries {A : F} (d : Source.Closed A) := collect d.proof [A]

theorem closedValid {A : F} (d : Source.Closed A) : Valid (closedEntries d) :=
  collectValid d.valid

theorem closedCovered {A : F} (d : Source.Closed A) (g : Ctx) :
    Covered (closedEntries d) (Replay.lower d.use g) g := by
  rw [lowerCovered]
  exact fun _ h => h

end Stock

end TimeTravelZF.Aux.Replay.Numeric.Internal
