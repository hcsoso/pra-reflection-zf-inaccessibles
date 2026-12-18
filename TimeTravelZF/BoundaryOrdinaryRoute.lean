import TimeTravelZF.BoundaryOrdinaryStep
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Ordinary
open Frame (fuel inside)
variable {driver : Program 3}

open TreeScan.Library (Reach)
open TreeScan.Library.Encode (code)
open Theory.Compile.TowerReplay (start)
variable {P E fallback : Program 3} {α υ depth nums : Nat}
variable {child : Aux.Tree} {Γ : Aux.Ctx} {bs : List Bool}

def tick : Program 3 := Inputs.Test.term (askDraw (roof .zero))
def tickEq (i v g : Term n) :
    Proof Δ (.eq (.ternary tick i v g) (askDraw (roof .zero))) := by
  have e : (askDraw (roof .zero)).subst (triple i v g) = askDraw (roof .zero) := by
    simp only [askDraw,ticket,roof,Source.cell,pair,Term.subst_binary,Term.subst_zero]
  rw [← e]
  exact Inputs.Test.termEq (triple i v g) _

/-- Zero is reserved for the first draw of an ordinary instruction.
The nonzero addresses outside the local witness table stay available
to the other branches of the interpreter. -/
def other (P fallback : Program 3) := ifZero.apply₃ P tick fallback
def policyAt (k : Nat) (P E fallback : Program 3) :=
  Selector.route k P E (other P fallback)

def noCollision (zero : Proof Δ (.eq (.ternary P i v g) .zero)) (k : Nat) :
    Proof Δ (Formula.eq (.ternary (Selector.test k P) i v g) .one).neg := by
  refine .impIntro (Selector.casesHit (k := k) (P := P) (i := i) (z := v) (g := g) assumeEq ?_)
  intro _ α υ depth nums child Γ _
  have nz : Proof Δ (nonzeroTerm (code (witnessSite α υ depth nums child Γ))) :=
    Library.Encode.liveRaw _ _
  exact .impIntro (.impElim (PRA.under _ (PRA.under _ nz))
    ((Proof.symmEq assumeEq).eqTrans (PRA.under _ (PRA.under _ zero))))

def issue (zero : Proof Δ (.eq (.ternary P i v g) .zero)) (k : Nat) (E fallback : Program 3) :
    Proof Δ (.eq (.ternary (policyAt k P E fallback) i v g) (askDraw (roof .zero))) := by
  have miss := Selector.miss (noCollision zero k) E (other P fallback)
  exact miss.eqTrans ((ternaryComp .ifZero P tick fallback (triple i v g)
    zero (tickEq i v g) (.refl _)).eqTrans (zeroBranch _ _))

def delegate (absent : Proof Δ (Formula.eq (.ternary (Selector.test k P) i v g) .one).neg)
    (livePC : Proof Δ (nonzeroTerm (.ternary P i v g))) (E fallback : Program 3) :
    Proof Δ (.eq (.ternary (policyAt k P E fallback) i v g) (.ternary fallback i v g)) :=
  (Selector.miss absent E (other P fallback)).eqTrans
    ((ternaryComp .ifZero P tick fallback (triple i v g) (.refl _) (.refl _) (.refl _)).eqTrans
      (chooseRight livePC _ _))

def execute (path : Reach (start k) bs (witnessSite α υ depth nums child Γ))
    (old : Proof Δ (current k (compile k (policyAt k P E fallback)) g i))
    (zero : Proof Δ (.eq (Selector.cursor k P E (other P fallback) g i) .zero))
    (ok : Proof Δ (entry (Selector.state k P E (other P fallback) g i) h))
    (lt : Proof Δ (Internal.lower h (.unary .succ l)))
    (atPC : Proof Δ (.eq (Selector.cursor k P E (other P fallback) g (.unary .succ i))
      (code (witnessSite α υ depth nums child Γ))))
    (room : Proof Δ (Internal.lower (size (Selector.objects k P E (other P fallback) g (.unary .succ i)))
      (.numeral depth)))
    (geo : Proof Δ (inside k (Selector.state k P E (other P fallback) g i)
      (Selector.boundAt k P E (other P fallback) g (.unary .succ i) α)
      (Selector.boundAt k P E (other P fallback) g (.unary .succ i) υ))) :
    let next := Term.unary .succ i
    Proof Δ (.conj (permitted k (compile k (policyAt k P E fallback)) g i)
      (.conj (Selector.successor k P E (other P fallback) g next α υ depth Γ)
        (entry (Selector.state k P E (other P fallback) g (.unary .succ next)) l))) :=
  twoDraws path old (issue zero k E fallback) ok lt atPC room geo

end Ordinary
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
