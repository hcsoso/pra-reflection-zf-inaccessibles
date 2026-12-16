import TimeTravelZF.TripGuards

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel
open Script.Scan Arithmetic.Program.Batch
variable {s N x z y t j a b c d u v w : Term n}
variable {xs : Fin 3 → Term n} {p q r : Program 3}

def move (x z y t j : Term n) := push .one (fields x z y t j)

def tickEq (N s x z y t j : Term n) :
    Proof Δ (.eq (.ternary tick N (.unary .succ s) (move x z y t j))
      (.ternary Trip.program N s (fields x z y t j))) := by
  let ys := input N (.unary .succ s) (move x z y t j)
  have hn : Proof Δ (.eq (.app (.proj 0) ys) N) := .equation (.proj 0 ys)
  have hs : Proof Δ (.eq (.app (.proj 1) ys) (.unary .succ s)) := .equation (.proj 1 ys)
  have hm : Proof Δ (.eq (.app (.proj 2) ys) (move x z y t j)) := .equation (.proj 2 ys)
  have tag := (firstEq hm).eqTrans (headEq _ _)
  have payload := (moreEq hm).eqTrans (tailEq _ _)
  have state := (unaryComp .pred _ ys hs).eqTrans (predSucc _)
  have off := (unaryComp .pred _ ys tag).eqTrans (predSucc _)
  exact takeSucc _ _ _ ys hs (takeSucc _ _ _ ys (hm.eqTrans (nodeEq _ _))
    (takeSucc _ _ _ ys tag (takeZero _ _ _ ys off
      (ternaryComp Trip.program _ _ _ ys hn state payload))))

def block (h : Guards Δ N s x z y t j a b c d u v w) :
    Proof Δ (.eq (.ternary runBlock N (.unary .succ s) (push (move x z y t j) .zero))
      (.unary .succ (result s a d u v j z))) :=
  (runCons _ _ _ _).eqTrans ((mapThree tick (.refl _) (runNil _ _) (.refl _)).eqTrans
    ((tickEq _ _ _ _ _ _ _).eqTrans (execute h)))

def markSize (h : Proof Δ (slot (dots s) t d)) :
    Proof Δ (.eq (.binary markWidth s t) (.unary Lists.size (history d))) := by
  let ys : Fin 2 → Term n := Fin.cases s (Fin.cases t Fin.elim0)
  have st : Proof Δ (.eq (.app (.proj 0) ys) s) := .equation (.proj 0 ys)
  have idx : Proof Δ (.eq (.app (.proj 1) ys) t) := .equation (.proj 1 ys)
  have ds := unaryComp .leftCode _ ys (unaryComp .rightCode _ ys st)
  have mark := (unaryComp .pred _ ys ((binaryComp Lists.lookup _ _ ys ds idx).eqTrans h)).eqTrans
    (predSucc _)
  exact unaryComp Lists.size _ ys (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys
    (unaryComp .rightCode _ ys mark)))

/-- A call uses the same pair twice. Its two companion tests and
the two repeated dot lookups are therefore shared. -/
structure Return (Δ : List (Formula n)) (N s y t j a d u v w : Term n) where
  key : Proof Δ (slot (dots s) y a)
  mark : Proof Δ (slot (dots s) t d)
  mates : Proof Δ (companion y a d)
  roof : Proof Δ (.eq (fst a) .one)
  past : Proof Δ (slot (fst s) (stamp d) u)
  size : Proof Δ (.eq (.unary Lists.size (history d)) (.unary .succ j))
  pivot : Proof Δ (slot (fst u) j v)
  image : Proof Δ (slot (history d) j w)
  paid : Proof Δ (nonzeroTerm (credit a))
  full : Proof Δ (.eq (credit v) N)
  identified : Proof Δ (same s w y)

def Return.guards (h : Return Δ N s y t j a d u v w) :
    Guards Δ N s y t y t j a d a d u v w :=
  ⟨h.key,h.mark,h.key,h.mark,h.mates,h.roof,h.mates,h.past,h.pivot,h.image,
    h.paid,h.full,h.identified⟩

def Return.width (h : Return Δ N s y t j a d u v w) :
    Proof Δ (.eq (.binary markWidth s t) (.unary .succ j)) :=
  (markSize h.mark).eqTrans h.size

def Return.tape (h : Return Δ N s y t j a d u v w) :
    Proof Δ (.eq (Env.tripTape y t (.binary markWidth s t)) (push (move y t y t j) .zero)) := by
  have idx := (mapOne .pred h.width).eqTrans (predSucc _)
  have tail := mapTwo .pairCode (.refl t) idx
  have pay := mapTwo .pairCode (.refl y) (mapTwo .pairCode (.refl t)
    (mapTwo .pairCode (.refl y) tail))
  exact mapTwo .nodeCode (mapTwo .nodeCode (.refl _) pay) (.refl _)

end TreeScan.Travel

end TimeTravelZF.Aux.Replay.Numeric.Internal
