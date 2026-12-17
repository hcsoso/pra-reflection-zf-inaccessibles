import TimeTravelZF.CounterPrefixRun
set_option autoImplicit false
namespace TimeTravelZF.ZFReduction
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Stopping
open Aux.Replay.Numeric.Internal
open Script Script.Scan Script.Counter PiOne TreeScan
open Script.Counter.Numerals Script.Counter.Evaluation

namespace Prefix
variable {n k r : Nat} {δ A : Signed.Formula} {Δ : List (Formula n)}
variable {xs ws : List (Term n)} {d g p b w : Term n} {P : Formula n}

/-- Only the original parameters are packed in the conclusion.
Counterexamples are introduced later, under the universal binders. -/
def target (xs : List (Term n)) (A : Signed.Formula) :=
  Term.binary .conclusionAt (.numeral A.code) (packedRev xs)

def checked (xs : List (Term n)) (A : Signed.Formula) (p : Term n) :=
  Formula.eq (.binary checkZF p (target xs A)) .one

def beginAt (a : Term n) (xs : List (Term n)) (g : Term n)
    (h : Ready Δ (opened a xs g)) :
    Rich Δ xs.reverse (opened a xs g).depth (opened a xs g).context where
  scope := h.scope
  values := openingValues a xs g
  cover := by
    rw [List.length_reverse]
    have e : (opened a xs g).depth = .numeral (xs.length+1) := by
      rw [Nat.add_comm]
      exact depthAt _ a xs 1 _
    rw [e]
    exact numeralCover _
  omegaHere := by
    rw [List.length_reverse]
    exact openedOmega a xs g

def start (ok : A.arity ≤ xs.length) (sub : Run xs.reverse A P)
    (yes : Proof Δ (checked xs A p)) (fail : Proof Δ P) :
    LeftRun Δ (target xs A) p
      (openingScript (matrixCode xs.length A) sub.code xs)
      (openingLength sub.cost xs) := by
  let a := matrixCode (n := n) xs.length A
  let g := TreeScan.push (target xs A) .zero
  have ready : Ready Δ ⟨.zero,g,block omegaCode (bindRev a xs)⟩ :=
    ⟨scopeCons (.conjLeft (proofEnd p (target xs A) yes)) (nilScope _),
      memTransport (.refl _) (targetEq A xs ok).symmEq (presentHead _ _)⟩
  have result := openSentence (q := sub.code) (t := sub.cost) (b := pending p (target xs A))
    xs ready (fun h => by
      refine sub.run _ (beginAt a xs g h) ?_ fail
      rw [List.length_reverse]
      have mem := h.mem
      unfold opened at mem
      rw [body_eq] at mem
      exact mem)
  exact ⟨.conjLeft result,.conjRight result⟩

def contradictionCode (xs : List (Term n)) (A : Signed.Formula) (p q : Term n) :=
  Counter.join (target xs A) (openingScript (matrixCode xs.length A) q xs) p

def conflict (ok : A.arity ≤ xs.length) (sub : Run xs.reverse A P)
    (yes : Proof Δ (checked xs A p)) (fail : Proof Δ P) :
    Proof Δ (replayData.passes (contradictionCode xs A p sub.code)) :=
  (start ok sub yes fail).finish yes

end Prefix
end TimeTravelZF.ZFReduction
