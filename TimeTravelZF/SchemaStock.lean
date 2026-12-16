import TimeTravelZF.ArithmeticStock
import TimeTravelZF.AtomicClauses

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric

namespace Source.Family
def rawProof : Der 7 0 [F.mem 1 6,(belongsAt 1 6).neg] :=
  Der.rawBelongs (i := 1) (j := 6) (by decide) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- Store the proof at the width forced by its assumptions. The caller
inside Replacement has three additional slots. -/
def joinProof : Der 5 0 [sameAt 4 0,sameAt 1 0,(sameAt 4 1).neg] :=
  Der.sameJoin (a := 4) (b := 0) (c := 1) (by decide) (by decide) (by decide)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

end Source.Family

namespace Internal.Stock
open Source Source.Clause

def helpers : List Book :=
  [book symmClosed, book (congrClosed .eq), book (congrClosed .mem)]

def entries {n m : Nat} {g : Ctx} (d : Der n m g) := collect d.erase g

def sourceStock := fixedStock ++ (library helpers ++
  (entries Family.rawProof ++ entries Family.joinProof))

theorem sourceValid : Valid sourceStock :=
  append fixedValid (append (libraryValid helpers)
    (append (collectValid Family.rawProof.checked) (collectValid Family.joinProof.checked)))

def SupportedTree (t : Tree) (g : Ctx) := Covered sourceStock t g

theorem noLeaves {t : Tree} {g : Ctx} (e : collect t g = []) : SupportedTree t g := by
  intro x h
  rw [e] at h
  contradiction

theorem both {x y t : Tree} {g a b : Ctx} (h : SupportedTree x a) (k : SupportedTree y b)
    (e : collect t g = collect x a ++ collect y b) : SupportedTree t g := by
  intro z hz
  rw [e] at hz
  exact (List.mem_append.mp hz).elim (h z) (k z)

theorem fixedUse {A : F} {d : Source.Closed A} (mem : book d ∈ fixedBooks) (g : Ctx) :
    SupportedTree d.use g := by
  have s := (lowerCovered _ _ _).mp (libraryCovered (d := d) mem g)
  exact fun e h => List.mem_append_left _ (s e h)

theorem helperUse {A : F} {d : Source.Closed A} (mem : book d ∈ helpers) (g : Ctx) :
    SupportedTree d.use g := by
  have s := (lowerCovered _ _ _).mp (libraryCovered (d := d) mem g)
  exact fun e h => List.mem_append_right _ (List.mem_append_left _ (s e h))

theorem reflSupport (i : Nat) (g : Ctx) : SupportedTree (reflTree i) g := by
  apply both (fixedUse (d := diagonalLeaf) (List.mem_cons_self ..) (Source.failure :: g))
    (noLeaves (t := .instanceAt (Source.diagonal 0).neg i (.clash (Source.diagonal i).neg))
      (g := Source.failure.neg :: g) (by rfl))
  rfl

theorem rawSupport : SupportedTree Family.rawProof.erase [F.mem 1 6,(belongsAt 1 6).neg] :=
  fun _ h => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))

theorem joinSupport :
    SupportedTree Family.joinProof.erase [sameAt 4 0,sameAt 1 0,(sameAt 4 1).neg] :=
  fun _ h => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))

end Internal.Stock
end TimeTravelZF.Aux.Replay.Numeric
