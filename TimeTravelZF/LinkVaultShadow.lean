import TimeTravelZF.LinkVaultGuardClash

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Frozen
open Correspondence
local notation "numeric" => Library.Partial.Walk.code
namespace Shadow
variable {q e : Term n}
/-- The parallel tree stores only numerical labels. The physical certificate
still supplies the annotations, pointers and actual numerical witnesses. -/
def stamped (q z : Term n) := Formula.eq z (node q (lhs z) (rhs z))
def child (q z ok : Term n) := Formula.conj (stamped q z) (.eq ok .one)
def atoms (q : Term n) :=
  Formula.conj (.imp (.eq (hd q) (.numeral 6)) (.eq (lhs q) (rhs q)))
    (.imp (.eq (hd q) (.numeral 7)) (Internal.lower (tl (rhs q)) (.unary .succ (tl (lhs q)))))
def denial (q t r : Term n) :=
  Formula.imp (.eq (hd q) (.numeral 8))
    (.eq (tl q) (numeric (Annotation.frame t) (sourceF r)))
def tests (f x t r q u v i j : Term n) :=
  Formula.conj (.eq (hd f) (hd q)) (.conj (atoms q) (.conj (denial q t r)
    (.conj (.imp (.eq (hd q) (.numeral 9))
      (.conj (child (lhs q) u i) (child (rhs q) v j)))
      (.conj (.imp (.eq (hd q) (.numeral 10)) (child (tl q) u i))
        (.imp (.eq (hd q) (.numeral 11))
          (child (Library.Partial.Walk.opened (tl q) (lhs x)) u i))))))
def schema : Formula 9 :=
  tests (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8)
theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _
def vals (f x t r q u v i j : Term n) : Fin 9 → Term n :=
  Fin.cases f (Fin.cases x (Fin.cases t (Fin.cases r (Fin.cases q (Fin.cases u
    (Fin.cases v (Fin.cases i (Fin.cases j Fin.elim0))))))))
set_option maxHeartbeats 800000 in
theorem inst (f x t r q u v i j : Term n) :
    schema.subst (vals f x t r q u v i j) = tests f x t r q u v i j := by
  simp only [schema,vals,tests,atoms,denial,child,stamped,Library.Partial.Walk.code,
    Library.Partial.Walk.opened,Env.nums,Annotation.frame,sourceF,Internal.lower,
    lhs,rhs,hd,tl,fst,snd,node,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_one,Term.numeral,Term.subst_zero,Term.subst,Fin.cases_zero]
  rfl

def fields : Arguments 3 9 :=
  let L := fun x : Program 3 => leftCode.apply₁ x
  let R := fun x : Program 3 => rightCode.apply₁ x
  let idx : Program 3 := .proj 0
  let c := L idx
  let z := R idx
  let h := tagP c
  let get := fun side : Program 3 → Program 3 =>
    readTable.apply₃ idx (.proj 1) (pairCode.apply₂ (side (bodyP c)) (side (bodyP z)))
  .cons (L h) (.cons (L (R h)) (.cons (L (R (R h))) (.cons (R (R (R h)))
    (.cons (tagP z) (.cons (L (bodyP z)) (.cons (R (bodyP z))
    (.cons (get L) (.cons (get R) .nil))))))))
def step : Program 3 := .comp (Test.code schema) fields
def value (c z : Term n) := Term.binary (paramCourse step) (pair c z) .zero
def valid (q c z : Term n) := child q z (value c z)
def facts (f x t r a b q u v : Term n) :=
  tests f x t r q u v (value a u) (value b v)
end Shadow
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
