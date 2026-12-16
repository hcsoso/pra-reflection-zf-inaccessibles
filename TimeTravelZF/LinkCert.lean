import TimeTravelZF.LinkProject

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
def header (f x t r : Term n) := pair f (pair x (pair t r))
def details (c : Term n) := snd (snd (hd c))
def note (c : Term n) := fst (details c)
def pointer (c : Term n) := snd (details c)
def matchesAt (f x c : Term n) :=
  Formula.eq c (node (header f x (note c) (pointer c)) (lhs c) (rhs c))

def localCheck (s w f x t r a b u v : Term n) :=
  Formula.conj (row Annotation.test s f x t) (.conj (row Links.test w f t r)
    (.conj (.imp (.eq (hd f) (.numeral 9))
      (.conj (.eq x (evidencePair (fst (tl x)) (snd (tl x))))
        (.conj (matchesAt (fst (tl f)) (fst (tl x)) a)
          (.conj (matchesAt (snd (tl f)) (snd (tl x)) b)
            (.conj (.eq u .one) (.eq v .one))))))
      (.conj (.imp (.eq (hd f) (.numeral 10))
        (.conj (.eq x (tagTerm 3 (pair (lhs x) (rhs x))))
          (.conj (matchesAt (tl f) (rhs x) a) (.eq u .one))))
        (.imp (.eq (hd f) (.numeral 11))
          (.conj (.eq x (tagTerm 4 (pair (lhs x) (rhs x))))
            (.conj (matchesAt (tl f) (rhs x) a) (.eq u .one)))))))

def schema : Formula 10 :=
  localCheck (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
    (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)

theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _

def vals (s w f x t r a b u v : Term n) : Fin 10 → Term n :=
  Fin.cases s (Fin.cases w (Fin.cases f (Fin.cases x (Fin.cases t
    (Fin.cases r (Fin.cases a (Fin.cases b (Fin.cases u (Fin.cases v Fin.elim0)))))))))

theorem inst (s w f x t r a b u v : Term n) :
    schema.subst (vals s w f x t r a b u v) = localCheck s w f x t r a b u v := by
  simp only [schema,vals,localCheck,row,matchesAt,evidencePair,tagTerm,node,header,note,pointer,
    details,lhs,rhs,fst,snd,hd,tl,pair,Formula.subst,Term.subst_one,Term.subst_binary,
    Term.subst_unary,Term.numeral,Term.subst_zero,Term.subst,Fin.cases_zero]
  rfl

def fields : Arguments 3 10 :=
  let L := fun x : Program 3 => leftCode.apply₁ x
  let R := fun x : Program 3 => rightCode.apply₁ x
  let i : Program 3 := .proj 0
  let history : Program 3 := .proj 1
  let env : Program 3 := .proj 2
  let h := tagP i
  let a := L (bodyP i)
  let b := R (bodyP i)
  let get := fun c => readTable.apply₃ i history c
  .cons (L env) (.cons (R env) (.cons (L h) (.cons (L (R h))
    (.cons (L (R (R h))) (.cons (R (R (R h))) (.cons a (.cons b
      (.cons (get a) (.cons (get b) .nil)))))))))

def step : Program 3 := .comp (Test.code schema) fields
def value (s w c : Term n) := Term.binary (paramCourse step) c (pair s w)
def valid (s w f x c : Term n) := Formula.conj (matchesAt f x c) (.eq (value s w c) .one)
def facts (s w f x t r a b : Term n) :=
  localCheck s w f x t r a b (value s w a) (value s w b)
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
