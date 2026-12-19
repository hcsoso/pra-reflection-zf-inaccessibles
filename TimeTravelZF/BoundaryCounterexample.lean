import TimeTravelZF.BoundaryTheoryRoot
import TimeTravelZF.CounterPrefixReflection
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Theory.Universal
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Stopping
open Aux.Replay.Numeric.Internal
open Script Script.Scan Script.Counter PiOne TreeScan
open Script.Counter.Numerals Script.Counter.Evaluation

open ZFReduction.Prefix
variable {n : Nat} {A : Signed.Formula} {Δ : List (Formula n)}
variable {xs : List (Term n)} {p : Term n} {P : Formula n}

def checked (b : Nat) (xs : List (Term n)) (A : Signed.Formula) (p : Term n) :=
  Formula.eq (.binary (Theory.check b) p (target xs A)) .one

def acceptEnd (b : Nat)
    (h : Proof Δ (.eq (.binary (scriptRun rules) p (firstState p (context b))) .one)) :
    Proof Δ (.eq (.unary (refute b) p) .one) := by
  let xs : Fin 1 → Term n := Fin.cases p Fin.elim0
  have e : Proof Δ (.eq (.unary (refute b) p) (.binary (scriptAccept rules) p (context b))) :=
    Aux.Replay.Numeric.binaryComp (scriptAccept rules) (.proj 0) (roots 1 b) xs
      (.equation (.proj 0 xs)) (rootsOne b xs)
  refine e.eqTrans ((acceptEquation _ _ _).eqTrans ((mapOne finalProgram h).eqTrans
    ((finalEquation _).eqTrans ((succBranch _ _ _).eqTrans ?_))))
  exact (mapThree .ifZero (predSucc _) (.refl _) (.refl _)).eqTrans (zeroBranch _ _)

/-- Keep the tower assumption on both sides of the cut. The generated
counterexample script exits directly into the saved denial frame. -/
def conflict (b : Nat) (ok : A.arity ≤ xs.length) (sub : Run xs.reverse A P)
    (yes : Proof Δ (checked b xs A p)) (fail : Proof Δ P) :
    Proof Δ (.eq (.unary (refute b) (contradictionCode xs A p sub.code)) .one) := by
  have facts := conclusionEnd b p (target xs A) yes
  let saved := Counter.stack p .zero (initialDenial b (target xs A)) .zero
  let a := matrixCode (n := n) xs.length A
  let g := TreeScan.push (target xs A) (context b)
  have ready : Counter.Ready Δ ⟨.zero,g,block omegaCode (bindRev a xs)⟩ :=
    ⟨scopeCons (.conjLeft facts) (Compile.scope b),
      memTransport (.refl _) (targetEq A xs ok).symmEq (presentHead _ _)⟩
  have result := openSentence (q := sub.code) (t := sub.cost) (b := saved)
    xs ready (fun h => by
      refine sub.run _ (beginAt a xs g h) ?_ fail
      rw [List.length_reverse]
      have mem := h.mem
      unfold opened at mem
      rw [ZFReduction.body_eq] at mem
      exact mem)
  let l := openingScript a sub.code xs
  refine acceptEnd b (pad (joinBudget (target xs A) p (.conjLeft result)) ?_)
  exact (runFirst _ _ _).eqTrans
    ((mapTwo (scriptRun rules) (.refl _) (Counter.cutAt l p (context b) .zero (.conjLeft facts))).eqTrans
      ((runAdd rules _ _ _).eqTrans ((mapTwo (scriptRun rules) (.refl p) (.conjRight result)).eqTrans
        (.conjRight facts))))

end TimeTravelZF.Inaccessible.Theory.Universal
