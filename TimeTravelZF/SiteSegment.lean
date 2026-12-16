import TimeTravelZF.SiteRows

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Placement
open Script.Scan Anchor Lowering Exit Reindex
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

open Arithmetic.Program.Batch

def joinLaw : Law where
  claim g h k := .conj (.eq (cat g .zero) g) (.eq (cat (cat g h) k) (cat g (cat h k)))
  free _ _ _ := .conj (.eq _ _) (.eq _ _)
  subst := by intros; simp only [cat,Formula.subst,Term.subst_binary,Term.subst_zero]

def joinRules : joinLaw.Rules where
  nil h k := .conjIntro (catNil _) ((mapTwo Lists.append (catNil h) (.refl k)).eqTrans
    (catNil _).symmEq)
  cons x g h k ih := .conjIntro
    ((catCons x g .zero).eqTrans (mapTwo .nodeCode (.refl _) (.conjLeft ih)))
    ((mapTwo Lists.append (catCons x g h) (.refl k)).eqTrans ((catCons _ _ _).eqTrans
      ((mapTwo .nodeCode (.refl _) (.conjRight ih)).eqTrans (catCons _ _ _).symmEq)))

def dropWidth (g h : Term n) : Proof Δ (.eq (drop (size g) (cat g h)) h) :=
  (mapTwo Lists.drop (addZero _).symmEq (.refl _)).eqTrans
    ((suffixLaw.prove suffixRules g h .zero).eqTrans (dropZero _))

def advance (p i g : Term n) :
    Proof Δ (.eq (drop (plus p i) g) (drop i (drop p g))) := by
  let l := drop (plus (rise p) (.var 0)) (rise g)
  let r := drop (.var 0) (drop (rise p) (rise g))
  have h : Proof Δ ((Formula.eq l r).instantiate i) := by
    refine eqInd l r i ?_ ?_
    · simp only [l,r,drop,plus,Formula.instantiate,Formula.subst,Term.subst_binary,
        dropRise,Term.subst,Fin.cases_zero]
      exact (mapTwo Lists.drop (addZero _) (.refl _)).eqTrans (dropZero _).symmEq
    · simp only [l,r,drop,plus,atSuccessor,Formula.subst,Term.subst_binary,
        stepRise,Term.subst,Fin.cases_zero]
      exact (mapTwo Lists.drop (addSucc _ _) (.refl _)).eqTrans
        ((dropNext _ _).eqTrans ((popMap assumeEq).eqTrans (dropNext _ _).symmEq))
  simpa only [l,r,drop,plus,Formula.instantiate,Formula.subst,Term.subst_binary,
    dropRise,Term.subst,Fin.cases_zero] using h

def tailAt (t pc x : Term n) := drop (size (entries x)) (drop pc t)
def part (t pc x : Term n) := Formula.eq (drop pc t) (cat (entries x) (tailAt t pc x))

def place (e : Proof Δ (.eq (drop pc t) (cat (entries x) h))) : Proof Δ (part t pc x) :=
  e.eqTrans (mapTwo Lists.append (.refl _) ((mapTwo Lists.drop (.refl _) e).eqTrans
    (dropWidth _ _)).symmEq)

def start (x : Term n) : Proof Δ (part (entries x) .zero x) :=
  place (h := .zero) ((dropZero _).eqTrans
    (Proof.conjLeft (joinLaw.prove joinRules (entries x) .zero .zero)).symmEq)

def expand (e : Proof Δ (part t pc x)) (h : Proof Δ (.eq (entries x) y)) :
    Proof Δ (.eq (drop pc t) (cat y (tailAt t pc x))) :=
  e.eqTrans (mapTwo Lists.append h (.refl _))

def both (e : Proof Δ (.eq (drop pc t) (cat (cat (entries l) (entries r)) h))) :
    Proof Δ (part t pc l) × Proof Δ (part t (plus pc (size (entries l))) r) := by
  have joined := e.eqTrans (.conjRight (joinLaw.prove joinRules _ _ _))
  exact ⟨place joined, place ((advance _ _ _).eqTrans
    ((mapTwo Lists.drop (.refl _) joined).eqTrans (dropWidth _ _)))⟩

end TreeScan.Travel.Placement

end TimeTravelZF.Aux.Replay.Numeric.Internal
