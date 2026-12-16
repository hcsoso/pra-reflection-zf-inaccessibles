import TimeTravelZF.TripAgreementReverseAligned

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Scoped
open Rename.Embed (embedded)
variable {E : Formula n}
/-- A test at the source code with enough space for both source and
embedded walks. The number of free slots grows at binders. -/
def limit (k r : Term n) := plus (Rename.depth (snd k) r) (fst k)
def resultAt (f r k : Term n) := ObjectWalk.check (embedded f) r (embedded f) r (snd k)
def premises (f r k : Term n) :=
  Formula.conj (Internal.lower r f) (.conj (Internal.lower r (embedded f))
    (.conj (Internal.lower (fst (snd k)) r) (fitsAt (limit k r) f)))
def claim (f r k : Term n) := Formula.imp (premises f r k) (resultAt f r k)
def schema : Formula 3 := claim (.var 0) (.var 1) (.var 2)
theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _ | exact .falsum
theorem inst (f r k : Term n) : schema.subst (input f r k) = claim f r k := by
  simp only [schema,claim,premises,limit,resultAt,ObjectWalk.check,addr,embedded,Internal.lower,
    fitsAt,nonzeroTerm,Formula.neg,pair,fst,snd,plus,Rename.depth,input,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst,Fin.cases_zero]
  rfl

open Archive.Links.Cert.Vault.Special.Support.Check.Origin.Weight (selectors)
def test : Program 2 := .comp (Test.code schema) selectors
def below (k i : Term n) := Inputs.passes test i k

def testEq (f r k : Term n) :
    Proof Δ (.eq (.binary test (pair f r) k) (.app (Test.code schema) (input f r k))) := by
  let ys : Fin 2 → Term n := Fin.cases (pair f r) (Fin.cases k Fin.elim0)
  have idx : Proof Δ (.eq (.app (.proj 0) ys) (pair f r)) := .equation (.proj 0 ys)
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ys selectors)
    (ys := input f r k) (.equation (.comp _ selectors ys)) ?_
  exact Annotation.consEq ((unaryComp .leftCode _ ys idx).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys idx).eqTrans (pairFields.right _ _))
      (Annotation.consEq (.equation (.proj 1 ys)) (fun j => Fin.elim0 j)))

def earlier (ih : Proof Δ (below k i)) (lt : Proof Δ (Internal.lower i (.unary .succ (pair f r))))
    (fit : Proof Δ (Internal.lower r f)) (room : Rename.Room Δ (embedded f) r (snd k))
    (sc : Proof Δ (fitsAt (limit k r) f)) : Proof Δ (resultAt f r k) := by
  have h := (Test.correct _ free).take ((testEq f r k).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at h
  exact .impElim h (.conjIntro fit (.conjIntro room.fits (.conjIntro room.cap sc)))

structure Rule (k : Term n) (E : Formula n) where
  slot : ∀ {Γ : List (Formula n)} {i r : Term n}, Proof Γ E →
    Proof Γ (Internal.lower (limit k r) (.unary .succ i)) → Proof Γ (atSlot (snd k) r i i)

structure Frame (Δ : List (Formula n)) (f r k : Term n) (E : Formula n) where
  rule : Rule k E
  ev : Proof Δ E
  ih : Proof Δ (below k (pair f r))
  fit : Proof Δ (Internal.lower r f)
  room : Rename.Room Δ (embedded f) r (snd k)
  scope : Proof Δ (fitsAt (limit k r) f)
end Scoped
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
