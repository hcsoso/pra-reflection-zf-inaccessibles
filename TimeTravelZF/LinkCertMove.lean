import TimeTravelZF.LinkCertBound

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
def atNode (ih : Proof Δ (below s t w z c)) (old : Proof Δ (valid s w f x c))
    (data : Proof Δ (row Annotation.test t f x (note c)))
    (link : Proof Δ (row Links.test z f (note c) (pointer c))) :
    Proof Δ (valid t z f x c) := by
  have loc := read old
  have eq := Proof.conjLeft old
  have ltA := replaceBound eq.symmEq (.refl _) (leftSmaller _ _ _)
  have ltB := replaceBound eq.symmEq (.refl _) (rightSmaller _ _ _)
  have newFacts : Proof Δ (facts t z f x (note c) (pointer c) (lhs c) (rhs c)) := by
    refine .conjIntro data (.conjIntro link (.conjIntro ?_ ?right))
    case right =>
      have both := Proof.conjRight (Proof.conjRight (Proof.conjRight loc))
      refine .conjIntro (.impIntro ?_) (.impIntro ?_)
      · let Q := Formula.eq (hd f) (.numeral 10)
        have row := Proof.impElim (PRA.under Q (Proof.conjLeft both)) assumeEq
        exact .conjIntro (.conjLeft row) (earlier (PRA.under Q ih) (PRA.under Q ltA) (.conjRight row))
      · let Q := Formula.eq (hd f) (.numeral 11)
        have row := Proof.impElim (PRA.under Q (Proof.conjRight both)) assumeEq
        exact .conjIntro (.conjLeft row) (earlier (PRA.under Q ih) (PRA.under Q ltA) (.conjRight row))
    refine .impIntro ?_
    let P := Formula.eq (hd f) (.numeral 9)
    have all := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight (Proof.conjRight loc)))) assumeEq
    have parts := Proof.conjRight all
    have rest := Proof.conjRight parts
    have values := Proof.conjRight rest
    have A := earlier (PRA.under P ih) (PRA.under P ltA)
      (.conjIntro (Proof.conjLeft parts) (Proof.conjLeft values))
    have B := earlier (PRA.under P ih) (PRA.under P ltB)
      (.conjIntro (Proof.conjLeft rest) (Proof.conjRight values))
    exact .conjIntro (.conjLeft all) (.conjIntro (.conjLeft parts)
      (.conjIntro (.conjLeft rest) (.conjIntro (.conjRight A) (.conjRight B))))
  exact .conjIntro eq ((mapTwo (paramCourse step) eq (.refl (pair t z))).eqTrans
    (.conjRight (make newFacts)))

def afterDraw (N p s y k : Term n) :=
  Annotation.world N p (Birth.output N s y (.unary .succ k))

def drawStep (ih : Proof Δ (below (Annotation.world N p s) (afterDraw N p s y k) w w i)) :
    Proof Δ (below (Annotation.world N p s) (afterDraw N p s y k) w w (.unary .succ i)) := by
  refine advance ih (.impIntro ?_)
  let P := valid (Annotation.world N p s) w (formula i) (physical i) i
  have old := branchAssumption (Δ := Δ) P
  have loc := read old
  exact .conjRight (atNode (PRA.under P ih) old (Annotation.drawRow y k (.conjLeft loc))
    (.conjLeft (.conjRight loc)))

def allDraw (N p s y k w i : Term n) :
    Proof Δ (below (Annotation.world N p s) (afterDraw N p s y k) w w i) := by
  let z := base (Annotation.world N p s) (afterDraw N p s y k) w w
  have shift : rise z = base (Annotation.world (rise N) (rise p) (rise s))
      (afterDraw (rise N) (rise p) (rise s) (rise y) (rise k)) (rise w) (rise w) := by
    have prep : rise (.app Birth.Code.prepare (Birth.args N s y (.unary .succ k))) =
        Term.app Birth.Code.prepare (Birth.args (rise N) (rise s) (rise y) (.unary .succ (rise k))) := by
      unfold rise
      rw [Term.rename]
      congr 1
      funext j
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j))) j
      · rfl
      · rfl
      · change Term.rename Fin.succ (pair y (.unary .succ k)) = _
        simp only [Birth.args,input,pair,Fin.cases_succ,Fin.cases_zero,Term.rename_binary,Term.rename_unary]
    unfold rise at prep
    simp only [z,base,afterDraw,Annotation.world,Birth.output,Birth.loop,Birth.mid,pair,rise,
      Term.rename_binary,Term.rename_unary,Term.rename_ternary,prep]
  let A := passes check5 (.var 0) (rise z)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty check5 z
    · simp only [A,passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      rw [shift]
      exact .impIntro (drawStep (N := rise N) (p := rise p) (s := rise s) (y := rise y)
        (k := rise k) (w := rise w) (i := .var 0) assumeEq)
  unfold below passes bad
  simpa only [A,passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def draw (y k : Term n) (ok : Proof Δ (valid (Annotation.world N p s) w f x c)) :
    Proof Δ (valid (afterDraw N p s y k) w f x c) :=
  earlier (allDraw N p s y k w (.unary .succ c)) (withinSelf _) ok
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
