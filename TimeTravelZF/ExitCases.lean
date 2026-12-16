import TimeTravelZF.ExitStep

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Exit
open Script.Scan Anchor Lowering
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg : Term n}

variable {ctx f : Term n}

def clashStep (p : Term n) (ok : Proof Δ (valid N g s))
    (e : Fields Δ c 0 f ctx l b xs)
    (sel : Proof Δ (selected ctx xs (neg f) (denial y t frame deps)))
    (ret : Return Δ N s y t j a d u v w) :
    Proof Δ (advanced N p g s c y t j a d u v frame deps (get ctx xs f)) :=
  run p ok (op := 0) (by unfold terminal; decide) e.tag
    ((clash e).eqTrans (mapTwo .pairCode (getEq sel) (.refl _))) ret

def splitStep (p : Term n) (ok : Proof Δ (valid N g s))
    (e : Fields Δ c 4 (pair f i) ctx l b xs)
    (sel : Proof Δ (selected ctx xs (neg (push (.numeral 9) (pair f i))) (denial y t frame deps)))
    (ret : Return Δ N s y t j a d u v w) :
    Proof Δ (advanced N p g s c y t j a d u v frame deps
      (push (.numeral 2) (pair (get ctx xs f) (get ctx xs i)))) :=
  run p ok (op := 4) (by unfold terminal; decide) e.tag
    ((splitArgs e).eqTrans (mapTwo .pairCode (getEq sel) (.refl _))) ret

def objectStep (p : Term n) (ok : Proof Δ (valid N g s))
    (e : Fields Δ c 7 (pair f i) ctx l b xs)
    (sel : Proof Δ (selected ctx xs (neg (push (.numeral 10) f)) (denial y t frame deps)))
    (ret : Return Δ N s y t j a d u v w) :
    Proof Δ (advanced N p g s c y t j a d u v frame deps
      (push (.numeral 3) (pair (.binary objectAt b i) (get ctx xs (premise l))))) :=
  run p ok (op := 7) (by unfold terminal; decide) e.tag
    ((objectArgs e).eqTrans (mapTwo .pairCode (getEq sel) (.refl _))) ret

def numberStep (p : Term n) (ok : Proof Δ (valid N g s))
    (e : Fields Δ c 9 (pair f i) ctx l b xs)
    (sel : Proof Δ (selected ctx xs (neg (push (.numeral 11) f)) (denial y t frame deps)))
    (ret : Return Δ N s y t j a d u v w) :
    Proof Δ (advanced N p g s c y t j a d u v frame deps
      (push (.numeral 4) (pair (.binary numberAt b i) (get ctx xs (premise l))))) :=
  run p ok (op := 9) (by unfold terminal; decide) e.tag
    ((numberArgs e).eqTrans (mapTwo .pairCode (getEq sel) (.refl _))) ret

end TreeScan.Travel.Exit

end TimeTravelZF.Aux.Replay.Numeric.Internal
