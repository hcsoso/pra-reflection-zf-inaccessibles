import TimeTravelZF.ArithmeticLeaves

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Stock
open Coding Arithmetic.Stopping Source

abbrev Book := Σ A : F, Source.Closed A

def library (books : List Book) : List Entry := books.flatMap (fun d => closedEntries d.2)

theorem libraryValid (books : List Book) : Valid (library books) := by
  intro e h
  obtain ⟨d, _, he⟩ := List.mem_flatMap.mp h
  exact closedValid d.2 e he

theorem libraryCovered {books : List Book} {A : F} {d : Source.Closed A}
    (mem : (⟨A,d⟩ : Book) ∈ books) (g : Ctx) :
    Covered (library books) (Replay.lower d.use g) g := by
  intro e he
  exact List.mem_flatMap.mpr ⟨⟨A,d⟩, mem, closedCovered d g e he⟩

def book {A : F} (d : Source.Closed A) : Book := ⟨A,d⟩

def fixedBooks : List Book :=
  [book diagonalLeaf, book (axiomLeaf .extensionality trivial), book (axiomLeaf .empty trivial),
   book (axiomLeaf .pairing trivial), book (axiomLeaf .union trivial),
   book (axiomLeaf .powerSet trivial), book (axiomLeaf .infinity trivial),
   book (axiomLeaf .regularity trivial)]

def fixedStock := library fixedBooks

theorem fixedValid : Valid fixedStock := libraryValid fixedBooks

def Entry.key (e : Entry) := pair (instruction e.tree) (listCode formulaCode e.ctx)
def Entry.code (e : Entry) := pairCode.apply₂ (Quote.op e.tree) (Quote.contextP e.ctx)

theorem Entry.eval_code (e : Entry) (xs : Fin 2 → Nat) : e.code.eval xs = e.key := by
  simp only [code,key,app₂,Quote.eval_op,Quote.eval_contextP,eval_pairCode]

def inputKey := pairCode.apply₂ (.proj 0 : Program 2) (.proj 1)

def distance (x y : Program 2) := add.apply₂ (sub.apply₂ x y) (sub.apply₂ y x)

def lookup : List Entry → Program 2
  | [] => .zero 2
  | e :: es => ifZero.apply₃ (distance inputKey e.code) (constNat 2 1) (lookup es)

theorem eval_distance (x y : Program 2) (xs : Fin 2 → Nat) :
    (distance x y).eval xs = 0 ↔ x.eval xs = y.eval xs := by
  simp only [distance,app₂,eval_add,eval_sub]
  omega

theorem lookup_iff (es : List Entry) (op ctx : Nat) :
    (lookup es).eval (two op ctx) = 1 ↔ ∃ e ∈ es, pair op ctx = e.key := by
  induction es with
  | nil => simp [lookup, Program.eval]
  | cons e es ih =>
    have h : inputKey.eval (two op ctx) = pair op ctx := by
      simp only [inputKey,app₂,project,first₂,last₂,eval_pairCode]
    rw [lookup,app₃,eval_ifZero,eval_constNat]
    simp only [eval_distance,h,Entry.eval_code,List.mem_cons]
    split
    · rename_i eq
      exact iff_of_true rfl ⟨e,Or.inl rfl,eq⟩
    · rename_i ne
      rw [ih]
      constructor
      · rintro ⟨a,ha,eq⟩
        exact ⟨a,Or.inr ha,eq⟩
      · rintro ⟨a,ha,eq⟩
        rcases ha with rfl | mem
        · exact False.elim (ne eq)
        · exact ⟨a,mem,eq⟩

theorem lookupSound {es : List Entry} (ok : Valid es) {op ctx : Nat}
    (h : (lookup es).eval (two op ctx) = 1) :
    ∃ e ∈ es, instruction e.tree = op ∧ listCode formulaCode e.ctx = ctx ∧ e.valid := by
  obtain ⟨e,mem,eq⟩ := (lookup_iff _ _ _).mp h
  unfold Entry.key at eq
  have both := congrArg Coding.unpair eq
  rw [unpair_pair,unpair_pair] at both
  exact ⟨e,mem,(congrArg Prod.fst both).symm,(congrArg Prod.snd both).symm,ok e mem⟩

end Stock

end TimeTravelZF.Aux.Replay.Numeric.Internal
