import TimeTravelZF.ExitLookup

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Exit
open Script.Scan Anchor Lowering
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg : Term n}

def key (frame : Term n) := fst (snd frame)
def addressAt (p i : Term n) := Term.unary .pred (.binary Lists.lookup p i)
def target (p frame : Term n) := Term.ternary .ifZero (fst frame)
  (push (addressAt p (key frame)) (.unary .succ (key frame))) .zero
def next (p frame deps arg j : Term n) :=
  pair (target p frame) (restored frame deps arg j)

def dispatch (p moves frame data : Term n) :
    Proof Δ (.eq (.binary dispatchCode p (pair moves (pair frame data)))
      (pair moves (pair (target p frame) (pair frame data)))) := by
  let ys : Fin 2 → Term n := Fin.cases p (Fin.cases (pair moves (pair frame data)) Fin.elim0)
  have table : Proof Δ (.eq (.app (.proj 0) ys) p) := .equation (.proj 0 ys)
  have cmd : Proof Δ (.eq (.app (.proj 1) ys) (pair moves (pair frame data))) := .equation (.proj 1 ys)
  have tape := (unaryComp .leftCode _ ys cmd).eqTrans (pairFields.left _ _)
  have saved := (unaryComp .rightCode _ ys cmd).eqTrans (pairFields.right _ _)
  have w := (unaryComp .leftCode _ ys saved).eqTrans (pairFields.left _ _)
  have kind := unaryComp .leftCode _ ys w
  have pc := unaryComp .leftCode _ ys (unaryComp .rightCode _ ys w)
  have addr := unaryComp .pred _ ys (binaryComp Lists.lookup _ _ ys table pc)
  have dest := ternaryComp .ifZero _ _ _ ys kind
    (binaryComp .nodeCode _ _ ys addr (unaryComp .succ _ ys pc)) (numeralEquation ys 0)
  exact binaryComp .pairCode _ _ ys tape (binaryComp .pairCode _ _ ys dest saved)

def ordinary (kind : Proof Δ (.eq (fst frame) .zero)) (row : Proof Δ (Travel.slot p (key frame) a)) :
    Proof Δ (.eq (target p frame) (push a (.unary .succ (key frame)))) :=
  (mapThree .ifZero kind (.refl _) (.refl _)).eqTrans ((zeroBranch _ _).eqTrans
    (mapTwo .nodeCode ((mapOne .pred row).eqTrans (predSucc _)) (.refl _)))

def special (p : Term n) (kind : Proof Δ (nonzeroTerm (fst frame))) :
    Proof Δ (.eq (target p frame) .zero) :=
  (mapThree .ifZero (Proof.impElim (zeroCases _) kind) (.refl _) (.refl _)).eqTrans
    (succBranch _ _ _)

def callEq (ret : Return Δ N s y t j a d u v w) (frame deps arg : Term n) :
    Proof Δ (.eq (call s (denial y t frame deps) arg)
      (pair (push (Travel.move y t y t j) .zero) (restored frame deps arg j))) := by
  have shift := mapTwo sendCode (.refl arg) ret.width
  exact (Env.returnEq _ _ _ _ _ _).eqTrans (mapTwo .pairCode ret.tape
    (mapTwo .pairCode (.refl _) (mapTwo .nodeCode shift (.refl _))))

def invokeEq (p : Term n) (ret : Return Δ N s y t j a d u v w) (frame deps arg : Term n) :
    Proof Δ (.eq (.ternary Numeric.invoke p s (pair (denial y t frame deps) arg))
      (pair (push (Travel.move y t y t j) .zero) (next p frame deps arg j))) := by
  let ys := input p s (pair (denial y t frame deps) arg)
  have table : Proof Δ (.eq (.app (.proj 0) ys) p) := .equation (.proj 0 ys)
  have state : Proof Δ (.eq (.app (.proj 1) ys) s) := .equation (.proj 1 ys)
  have args : Proof Δ (.eq (.app (.proj 2) ys) (pair (denial y t frame deps) arg)) :=
    .equation (.proj 2 ys)
  have reply := (ternaryComp callCode _ _ _ ys state (firstField args)
    (secondField args)).eqTrans (callEq ret frame deps arg)
  exact (binaryComp dispatchCode _ _ ys table reply).eqTrans (dispatch _ _ _ _)

end TreeScan.Travel.Exit

end TimeTravelZF.Aux.Replay.Numeric.Internal
