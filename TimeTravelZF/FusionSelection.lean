import TimeTravelZF.FusionDescent

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Fusion
open Script.Scan ZF.Bisimulation Rename
open Commute (remS remT envS envT delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)

open Source.Schema (selectP offset)
open Transfer (atMap)

def head (i r : Nat) : Proof Δ (.eq (.binary (selectP i r) .zero .zero) (.numeral i)) :=
  (Align.prependEq i (offset r) .zero .zero).eqTrans (zeroBranch _ _)

def tail (i r : Nat) (x : Term n) :
    Proof Δ (.eq (.binary (selectP i r) (.unary .succ x) .zero) (.binary .add x (.numeral r))) :=
  (Align.prependEq i (offset r) (.unary .succ x) .zero).eqTrans
    ((succBranch _ _ _).eqTrans ((mapTwo (offset r) (predSucc x) (.refl _)).eqTrans
      (Align.offsetEq r x .zero)))

def action (p : Program 2) (c j : Nat) (x : Term n) :=
  Term.ternary (underBinders p) x (.numeral c) (.numeral j)

def selectScheme (i r l m : Nat) (p : Program 2) (c j : Nat)
    (front : ∀ {n : Nat} {Γ : List (Formula n)},
      Proof Γ (.eq (action p c j (.numeral i)) (.numeral l)))
    (rest : ∀ {n : Nat} {Γ : List (Formula n)} (x : Term n),
      Proof Γ (.eq (action p c j (.binary .add x (.numeral r))) (.binary .add x (.numeral m)))) :
    Scheme := by
  refine ⟨selectP i r,p,selectP l m,c,j,?_⟩
  intro n Γ x
  refine casesOf (P := .eq x .zero) (Q := .eq x (.unary .succ (.unary .pred x))) (zeroCases x) ?_ ?_
  · have e : Proof (Formula.eq x .zero :: Γ) (.eq x .zero) := assumeEq
    exact (mapThree (underBinders p) ((mapTwo (selectP i r) e (.refl _)).eqTrans (head i r))
      (.refl _) (.refl _)).eqTrans
        (front.eqTrans ((mapTwo (selectP l m) e (.refl _)).eqTrans (head l m)).symmEq)
  · let y := Term.unary .pred x
    have e : Proof (Formula.eq x (.unary .succ y) :: Γ) (.eq x (.unary .succ y)) := assumeEq
    exact (mapThree (underBinders p) ((mapTwo (selectP i r) e (.refl _)).eqTrans (tail i r y))
      (.refl _) (.refl _)).eqTrans
        ((rest y).eqTrans ((mapTwo (selectP l m) e (.refl _)).eqTrans (tail l m y)).symmEq)

def liftBase (x : Term n) : Proof Δ (.eq (action liftIndex 0 0 x) (.unary .succ x)) := by
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases .zero Fin.elim0)
  exact (underZero liftIndex x .zero).eqTrans (unaryComp .succ (.proj 0) xs (.equation (.proj 0 xs)))

def shift (i r : Nat) : Scheme :=
  selectScheme i r (i+1) (r+1) liftIndex 0 0 (liftBase _)
    (fun x => (liftBase _).eqTrans (addSucc x (.numeral r)).symmEq)

def deeper (c r : Nat) (x : Term n) :
    Proof Δ (.eq (action liftIndex c 0 (.binary .add x (.numeral (r+c))))
      (.unary .succ (.binary .add x (.numeral (r+c))))) := by
  induction c with
  | zero => exact liftBase _
  | succ c ih =>
    have e := addSucc (Δ := Δ) x (.numeral (r+c))
    exact (mapThree (underBinders liftIndex) e (.refl _) (.refl _)).eqTrans
      ((underSucc liftIndex _ _ _).eqTrans (mapOne .succ (ih.eqTrans e.symmEq)))

def protect (c r : Nat) : Scheme :=
  selectScheme 0 (r+c+1) 0 (r+c+2) liftIndex (c+1) 0
    (Rename.boundZero _ _ _) (fun x => (deeper (c+1) r x).eqTrans (addSucc x _).symmEq)

def pop (r j : Nat) : Scheme :=
  selectScheme 0 (r+1) j r instantiateIndex 0 j
    ((underZero _ _ _).eqTrans ((Inst.indexEq _ _).eqTrans (zeroBranch _ _)))
    (fun x => (underZero _ _ _).eqTrans
      ((mapTwo instantiateIndex (addSucc x (.numeral r)) (.refl _)).eqTrans
        ((Inst.indexEq _ _).eqTrans ((succBranch _ _ _).eqTrans (predSucc _)))))

def plug (i r : Nat) : Scheme :=
  selectScheme 0 2 i (r+1) (selectP i r) 0 0
    ((underZero _ _ _).eqTrans (head _ _))
    (fun x => (underZero _ _ _).eqTrans
      ((mapTwo (selectP i r) ((addSucc x .one).eqTrans
        (mapOne .succ ((addSucc x .zero).eqTrans (mapOne .succ (addZero x))))) (.refl _)).eqTrans
          ((tail i r _).eqTrans ((succAdd _ _).eqTrans (addSucc x _).symmEq))))

variable {a d : Term n}

def lifted (i r : Nat) (sc : Proof Δ (fitsAt d a)) :
    Proof Δ (.eq (atMap liftIndex (atMap (selectP i r) a)) (atMap (selectP (i+1) (r+1)) a)) :=
  full (shift i r) rfl sc

def opened (r j : Nat) (sc : Proof Δ (fitsAt d a)) :
    Proof Δ (.eq (.binary (formulaRename instantiateIndex) (atMap (selectP 0 (r+1)) a) (.numeral j))
      (atMap (selectP j r) a)) :=
  full (pop r j) rfl sc

def plugged (i r : Nat) (sc : Proof Δ (fitsAt d a)) :
    Proof Δ (.eq (atMap (selectP i r) (atMap (selectP 0 2) a)) (atMap (selectP i (r+1)) a)) :=
  full (plug i r) rfl sc

end TreeScan.Fusion

end TimeTravelZF.Aux.Replay.Numeric.Internal
