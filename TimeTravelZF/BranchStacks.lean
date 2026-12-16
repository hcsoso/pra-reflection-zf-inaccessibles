import TimeTravelZF.DispatchRules

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script.Scan

def premiseCount : Nat → Nat
  | 0 | 1 | 2 | 3 => 0
  | 6 | 10 => 2
  | _ => 1

def below : Nat → Term n → Term n
  | 0, a => a
  | i+1, a => below i (tl a)

def outputs (g : Program 2) (f a : Term n) := hd (.binary g f a)

def Pops (g : Program 2) (k : Nat) :=
  ∀ {m : Nat} {Γ : List (Formula m)} (f a : Term m),
    Proof Γ (.eq (.binary g f a) (.binary .nodeCode (outputs g f a) (below k a)))

def outputNode {g : Program 2} {f a v t : Term n}
    (h : Proof Δ (.eq (.binary g f a) (.binary .nodeCode v t))) :
    Proof Δ (.eq (.binary g f a) (.binary .nodeCode (outputs g f a) t)) :=
  h.eqTrans (mapTwo .nodeCode ((mapOne .leftCode (mapOne .pred h)).eqTrans
    (headEq v t)).symmEq (.refl t))

def leafPops (g : Program 2) : Pops (Source.leafP g) 0 := by
  intro m Γ f a
  let xs : Fin 2 → Term m := Fin.cases f (Fin.cases a Fin.elim0)
  exact outputNode (binaryComp .nodeCode (g.apply₂ Source.param Source.gammaP)
    (.proj 1) xs (.refl _) (.equation (.proj 1 xs)))

def onePop (v : Program 2) : Pops (nodeCode.apply₂ v Source.tailP) 1 := by
  intro m Γ f a
  let xs : Fin 2 → Term m := Fin.cases f (Fin.cases a Fin.elim0)
  have arg : Proof Γ (.eq (.app (.proj 1) xs) a) := .equation (.proj 1 xs)
  exact outputNode (binaryComp .nodeCode v _ xs (.refl _) (moreEq arg))

def twoPops (v : Program 2) : Pops (nodeCode.apply₂ v (Lowering.bodyP Source.tailP)) 2 := by
  intro m Γ f a
  let xs : Fin 2 → Term m := Fin.cases f (Fin.cases a Fin.elim0)
  have arg : Proof Γ (.eq (.app (.proj 1) xs) a) := .equation (.proj 1 xs)
  exact outputNode (binaryComp .nodeCode v _ xs (.refl _) (moreEq (moreEq arg)))

def unaryPop (g : Program 3) (u v : Program 2) : Pops (Source.oneP g u v) 1 :=
  onePop (g.apply₃ u Source.gammaP v)

def binaryPops (g : Program 3) (u : Program 2) : Pops (Source.twoP g u) 2 :=
  twoPops (g.apply₃ u Source.gammaP (pairCode.apply₂ Source.firstP (Lowering.tagP Source.tailP)))

def freshPop (c : Program 1) (g : Program 2) : Pops (Source.freshP c g) 1 :=
  onePop (g.apply₂ (c.apply₁ Source.gammaP) Source.firstP)

open ZF.Bisimulation
def executablePops (j : Nat) (lt : j < 11) : Pops (executableBranches j) (premiseCount j) := by
  intro m Γ f a
  match j with
  | 0 => exact leafPops (Source.clash templates) f a
  | 1 => exact leafPops Source.reflexivity f a
  | 2 => exact leafPops Source.substitution f a
  | 3 => exact leafPops (Source.axiomsP Source.Family.separationProof Source.replacementProof) f a
  | 4 => exact freshPop (Source.ctx templates) Source.freshCell f a
  | 5 => exact unaryPop (Source.binary templates 1 3) Source.argsP Source.single f a
  | 6 => exact binaryPops (Source.binary templates 2 4) Source.argsP f a
  | 7 => exact unaryPop (Source.unary templates 6) Source.headP Source.firstP f a
  | 8 => exact unaryPop (Source.instanceP templates) Source.argsP Source.firstP f a
  | 9 => exact unaryPop (Source.unary templates 5) Source.headP Source.firstP f a
  | 10 => exact binaryPops (Source.cut templates) Source.headP f a
  | j+11 => exact False.elim (by omega)

/-- The first completed premise is the left operand and the second is
the right operand. This equation also exposes the untouched suffix. -/
def binaryOrder (g : Program 3) (u : Program 2) (f x y a : Term n) :
    let s := Term.binary .nodeCode x (.binary .nodeCode y a)
    Proof Δ (.eq (.binary (Source.twoP g u) f s)
      (.binary .nodeCode (.ternary g (.binary u f s) (.binary Source.gammaP f s)
        (.binary .pairCode x y)) a)) := by
  let s := Term.binary .nodeCode x (.binary .nodeCode y a)
  let xs : Fin 2 → Term n := Fin.cases f (Fin.cases s Fin.elim0)
  have arg : Proof Δ (.eq (.app (.proj 1) xs) s) := .equation (.proj 1 xs)
  have left := (firstEq arg).eqTrans (headEq _ _)
  have rest := (moreEq arg).eqTrans (tailEq _ _)
  have right := (firstEq rest).eqTrans (headEq _ _)
  have tail := (moreEq rest).eqTrans (tailEq _ _)
  exact binaryComp .nodeCode _ _ xs (ternaryComp g u Source.gammaP _ xs (.refl _)
    (.refl _) (binaryComp .pairCode _ _ xs left right)) tail

end Script.Scan

end TimeTravelZF.Aux.Replay.Numeric.Internal
