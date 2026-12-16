import TimeTravelZF.TripAgreementWalkRead

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
variable {P : Formula n} {m₁ m₂ : Nat}

def skip (tag : Proof Δ (.eq (hd f) (.numeral m₁))) (ne : m₁ ≠ m₂) :
    Proof Δ (.imp (.eq (hd f) (.numeral m₂)) P) :=
  .impIntro (.absurd (.impElim (Anchor.distinct _ _ ne)
    ((PRA.under _ tag.symmEq).eqTrans assumeEq)))

def tooHigh (tag : Proof Δ (.eq (hd f) (.numeral m₁))) (gt : m₂ < m₁) :
    Proof Δ (.imp (Internal.lower (.numeral m₂) (hd f)) P) := by
  have hi := toUpper (x := .numeral m₂) (Raise.numeralLe (Δ := Δ) (m₂+1) m₁ gt)
  exact .impIntro (.absurd (incompatible (replaceBound (.refl _) (PRA.under _ tag) assumeEq)
    (PRA.under _ hi)))

def noAtoms (g r u : Term n) (tag : Proof Δ (.eq (hd f) (.numeral m₁))) (hi : 5 < m₁) :
    Proof Δ (atoms f g r u) :=
  .conjIntro (tooHigh tag (by omega)) (.conjIntro
    (.impIntro (tooHigh (PRA.under _ tag) (by omega))) (skip tag (by omega)))

def make (tag : Proof Δ (.eq (hd f) (.numeral m₁))) (other : Proof Δ (.eq (hd g) (.numeral m₁)))
    (lo : 5 < m₁) (hi : m₁ ≤ 11) (body : Proof Δ (branches f g r t (table f r g t u))) :
    Proof Δ (check f r g t u) :=
  pack (.conjIntro (tag.eqTrans other.symmEq)
    (.conjIntro (replaceBound (.refl _) tag.symmEq (Raise.numeralLe _ _ hi))
      (.conjIntro (noAtoms _ _ _ tag lo) body)))

def access (f r g t u a b c d : Term n) := read f r g t u (addr a b c d)

def changeRead (ea : Proof Δ (.eq a x)) (ec : Proof Δ (.eq c y))
    (old : Proof Δ (access f r g t u a b c d)) :
    Proof Δ (access f r g t u x b y d) :=
  (mapThree .readTable (.refl _) (.refl _) (mapTwo .pairCode
    (mapTwo .pairCode ea.symmEq (.refl _)) (mapTwo .pairCode ec.symmEq (.refl _)))).eqTrans old

def simple (L : Proof Δ (Internal.lower r f)) (R : Proof Δ (Internal.lower t g))
    (l : Proof Δ (Internal.lower f (.unary .succ a))) (q : Proof Δ (Internal.lower g (.unary .succ c))) :
    Proof Δ (Internal.lower (addr f r g t) (.unary .succ (addr a r c t))) :=
  Compare.smaller (sameLevel L l) (sameLevel R q)

def deeper (L : Proof Δ (Internal.lower r f)) (R : Proof Δ (Internal.lower t g))
    (l : Proof Δ (Internal.lower f (.unary .succ a))) (q : Proof Δ (Internal.lower g (.unary .succ c))) :
    Proof Δ (Internal.lower (addr f r g t) (.unary .succ (addr a (.unary .pred r) c (.unary .pred t)))) :=
  Compare.smaller (TreeScan.underBinder L l) (TreeScan.underBinder R q)
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
