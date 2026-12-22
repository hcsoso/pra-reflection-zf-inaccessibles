import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineOpenAssembled
import TimeTravelZF.CertificateInstanceRaise
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Translation (split leftAt rightAt fromLeft fromRight fromTail fromDeeper)
open Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue extendBound slotBound scopedBy replaceBound)
open ArityProgram (termArity atomArity formulaArity)
open Bounds (inForm inTerm fitsWidth)
open Inaccessible.Induction
open TreeScan.Travel (pair fst snd)
variable {n : Nat} {Δ : List (Formula n)} {m w d v x y a b p q z : Term n}
set_option maxRecDepth 8000
set_option maxHeartbeats 300000
set_option pp.maxSteps 100

open Bounds (combine val field leftField rightField rowStep branch oneChild twoChildren combined fstAt sndAt)


namespace Checked
open SeedDescent (room)
open TreeScan.Travel.Inputs (Test.correct)
open ObjectWalk.DiagonalRead (accepts widthTest)
open Numerics.Eval.Wide (dual single)
def law (m d x : Term n) := accepts (room m d) x
def test := law (.var (n := 3) 0) (.var 1) (.var 2)
def spec : SeedDescent.Spec := ⟨ObjectRoom.code,TreeScan.Travel.Inputs.Test.code test⟩
theorem plain : QuantifierFree test := .eq _ _
theorem subLaw (m d x : Term n) : test.subst (Scan.inputs m d x) = law m d x := by
  simp only [test,law,accepts,room,fst,Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_one]
  rfl
def give (h : Proof Δ (law m d x)) : Proof Δ (spec.output m d x) := by
  rw [← subLaw] at h
  exact (Test.correct (Scan.inputs m d x) plain).give h
def read (h : Proof Δ (spec.output m d x)) : Proof Δ (law m d x) := by
  rw [← subLaw]
  exact (Test.correct (Scan.inputs m d x) plain).take h


def nodes (m d t x : Term n) : spec.Case m d (cons t x) := by
  refine spec.dispatch 0 t x (spec.unpack 0 x ?_) ?_
  · intro a b Γ _ ok
    let h := TreeScan.splitBound (Bounds.transport (pair0 a b) ok)
    exact give (dual 0 (by decide) (bound h.conjLeft) (bound h.conjRight))
  refine spec.dispatch 1 _ x (spec.unpack 1 x ?_) ?_
  · intro a b Γ _ ok
    let h := TreeScan.splitBound (Bounds.transport (pair1 a b) ok)
    exact give (dual 1 (by decide) (bound h.conjLeft) (bound h.conjRight))
  refine spec.dispatch 2 _ x (spec.unpack 2 x ?_) ?_
  · intro a b Γ _ ok
    let h := TreeScan.splitBound (Bounds.transport (pair2 a b) ok)
    exact give (dual 2 (by decide) (bound h.conjLeft) (bound h.conjRight))
  refine spec.dispatch 3 _ x ?_ ?_
  · intro Γ _ ok
    exact give (single 3 (by decide) (by decide) (bound (Bounds.transport (one3 _) ok)))
  refine spec.dispatch 4 _ x ?_ ?_
  · intro Γ _ ok
    exact give (single 4 (by decide) (by decide) (bound (Bounds.transport (one4 _) ok)))
  refine spec.dispatch 5 _ x (spec.unpack 5 x ?_) ?_
  · intro a b Γ _ ok
    exact give (Numerics.Eval.Wide.row a (bound (Bounds.transport (row _ _) ok)))
  refine spec.dispatch 6 _ x ?_ ?_
  · intro Γ _ _
    exact give (ObjectWalk.DiagonalRead.write (ObjectWalk.makeNumberAtom 6 (by decide) (by decide) _ _ _ _ _))
  refine spec.dispatch 7 _ x ?_ ?_
  · intro Γ _ _
    exact give (ObjectWalk.DiagonalRead.write (ObjectWalk.makeNumberAtom 7 (by decide) (by decide) _ _ _ _ _))
  refine spec.dispatch 8 _ x ?_ ?_
  · intro Γ h ok
    let p := spec.usePrior h (WidthScan.less d (rightBound _ _))
    exact give (ObjectWalk.DiagonalRead.deny (read (p.impElim (Bounds.transport (neg _) ok))))
  refine spec.dispatch 9 _ x (spec.unpack 9 x ?_) ?_
  · intro a b Γ h ok
    let v := Bounds.splitAt (join _ _) ok
    let p := spec.usePrior h (WidthScan.less d (Translation.lhsLt _ _ _))
    let q := spec.usePrior h (WidthScan.less d (Translation.rhsLt _ _ _))
    exact give (ObjectWalk.DiagonalRead.join (read (p.impElim v.conjLeft)) (read (q.impElim v.conjRight)))
  refine spec.dispatch 10 _ x ?_ ?_
  · intro Γ h ok
    let p := spec.usePrior h (WidthScan.deeper d (rightBound _ _))
    let l := read (p.impElim (widen (addSucc _ _).symmEq (child ok)))
    exact give (WidthScan.Capped.closeBinder ((mapTwo widthTest (addSucc _ _).symmEq (.refl _)).eqTrans l))
  refine spec.dispatch 11 _ x ?_ ?_
  · intro Γ h ok
    let p := spec.usePrior h (WidthScan.less d (rightBound _ _))
    let l := read (p.impElim (Bounds.transport (num _) ok))
    exact give (ObjectWalk.DiagonalRead.write (ObjectWalk.Pass.quantifyNumber (ObjectWalk.DiagonalRead.read l)))
  exact spec.impossible (Bounds.overflow rows _ x)

def atWidth (ok : Proof Δ (valid w x)) : Proof Δ (accepts w x) := by
  have eq := (Shifts.input (Δ := Δ) w .zero .zero).eqTrans (addZero _)
  let p := read ((spec.prove (spec.assemble (Bounds.nullEq rows) nodes) _ _ _).impElim (widen eq.symmEq ok))
  exact (mapTwo widthTest eq.symmEq (.refl _)).eqTrans p

def extend (lt : Proof Δ (Internal.lower d w)) (ok : Proof Δ (valid w x)) : Proof Δ (valid d x) :=
  scopedBy (needLive ok) (extendBound (TreeScan.incBound lt) (slotBound ok))

end Checked
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
