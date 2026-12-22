import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineWidthTrace
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open ClaimCode.Path.ArithmeticRead (direct directValid)
open TreeScan.Travel.Agreement
open Script.Scan (nonzeroTerm liveEq)
open Template (Row pairMove)
open Transfer Aux Aux.Replay
open Safe
open ScannerCode (fixedP)
open RootCut (four)
set_option maxRecDepth 9000
set_option maxHeartbeats 90000
set_option pp.maxSteps 120
namespace Links
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open TreeScan Lowering

open PathFold.Packed
open PRA.Specialize
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n m : Nat} {Δ : List (Formula n)} {w g a b c i d t p x y j : Term n}

open Carry (read wide number moveWide moveRead subRead subWide general exprPair wideEq)
open TreeScan.Travel.Inputs
open RootCut (four)
open Literal (terminalCheck)
variable {u l r : Term n}

open TupleCode (first rest stack run)
open GroupCode (rows down)
open Groups (state before backAt returning)
open Carry (exprMove equalFour)
variable {q : Term n}

namespace Trace
open ObjectWalk.DiagonalRead (accepts)


open Quote.Embed (render)
open ObjectWalk.DiagonalRead (widthTest openBinder)
open Script.Counter (block)

def change (e : Proof Δ (.eq x y)) (h : Proof Δ (accepts d x)) : Proof Δ (accepts d y) :=
  (mapTwo widthTest (.refl _) e.symmEq).eqTrans h

def right (h : Proof Δ (accepts d (rendered (block a b)))) :
    Proof Δ (accepts (.unary .succ d) (rendered b)) := by
  let l := change ((renderExists _).eqTrans (mapTwo .nodeCode (.refl _) (renderJoin a b))) h
  exact ObjectWalk.DiagonalRead.write
    (ObjectWalk.Pass.underBoth (ObjectWalk.DiagonalRead.read (openBinder l))).conjRight

theorem renderedAt (v : Fin m → Term n) (a : Term m) :
    render (Pattern.expr v a) = Pattern.expr v (rendered a) := by
  let σ : Fin 1 → Term m := fun _ => a
  have e : (rendered (.var (n := 1) 0)).subst σ = rendered a := by
    rw [rendered,Term.subst_unary]
    rfl
  rw [← e,plugged]
  rfl

theorem nextAt (v : Fin m → Term n) (a : Term m) :
    Carry.upOne (Pattern.expr v a) = Pattern.expr v (.unary .succ a) := by
  let σ : Fin 1 → Term m := fun _ => a
  have e : (Term.unary .succ (.var (n := 1) 0)).subst σ = .unary .succ a := by
    rw [Term.subst_unary]
    rfl
  rw [← e,plugged]
  rfl

def moveLink (ctx : Proof Δ (envOk w g)) (hd : Proof Δ (expression w d))
    (l : Quote.Link Δ w g x y) (h : Row Δ w g (fits x d)) : Row Δ w g (fits y d) := by
  let v := four x y d d
  have ok : ∀ i, Proof Δ (expression w (v i)) :=
    Fin.cases l.left (Fin.cases l.right (Fin.cases hd (Fin.cases hd (fun j => Fin.elim0 j))))
  have law : Proof (n := 4) [] (.imp (.eq (.var 0) (.var 1))
      (.imp (accepts (.var 2) (.var 0)) (accepts (.var 2) (.var 1)))) :=
    .impIntro (.impIntro (change (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
  let t := liftTwo ctx ok law l.row
    ((congrArg (Row Δ w g) (fitsEq v (.var 0) (.var 2))).mp h)
  exact (congrArg (Row Δ w g) (fitsEq v (.var 1) (.var 2))).mpr t

def peel (ctx : Proof Δ (envOk w g)) (hi : Proof Δ (expression w i)) (hb : Proof Δ (expression w b))
    (h : Row Δ w g (fits (render (Carry.frameAt i b)) (number d))) :
    Row Δ w g (fits (render b) (number (.unary .succ d))) := by
  let v := four i b (number d) i
  have ok : ∀ j, Proof Δ (expression w (v j)) :=
    Fin.cases hi (Fin.cases hb (Fin.cases (numeralOk _ _) (Fin.cases hi (fun j => Fin.elim0 j))))
  let t := TupleCode.frame (.var (n := 4) 0) (.var 1)
  have law : Proof [] (.imp (accepts (.var 2) (rendered t))
      (accepts (.unary .succ (.var 2)) (rendered (.var 1)))) :=
    .impIntro (right (.logical (.premise .zero)))
  have e : Carry.frameAt i b = Pattern.expr v t := by
    change Pattern.expr (Scan.slots (Pattern.expr v (.var 0)) (Pattern.expr v (.var 1)))
      (TupleCode.frame (.var 0) (.var 1)) = _
    rw [exprPair]
    simp only [t,TupleCode.frame,Script.Counter.block,TreeScan.existsCode,sourceJoin,joinCode,tagTerm,
      Pattern.substNum,Term.subst_binary,Term.subst_unary]
    rfl
  rw [e,renderedAt] at h
  let out := via ctx ok (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv ctx) law)
    ((congrArg (Row Δ w g) (fitsEq v (rendered t) (.var 2))).mp h)
  let r := (congrArg (Row Δ w g) (fitsEq v (rendered (.var 1)) (.unary .succ (.var 2)))).mpr out
  rw [← renderedAt,← nextAt] at r
  exact r.cast (moveFits (.refl _) (Carry.numberSucc d).symmEq)

def renderMove (e : Proof Δ (.eq x y)) : Proof Δ (.eq (render x) (render y)) :=
  Carry.exprMove (v := fun _ : Fin 1 => x) (z := fun _ : Fin 1 => y) (fun _ => e) _

def tail (d b i : Term n) := fits (render (Carry.remaining d b i)) (number (.unary .succ i))

def narrow (ctx : Proof Δ (envOk (.unary .succ d) g)) (ready : Proof Δ (Sequence.prepared d b c))
    (lt : Proof Δ (Internal.lower d (.unary .succ i))) (r : Row Δ (.unary .succ d) g (tail d b i)) :
    Row Δ (.unary .succ d) g (tail d b (.unary .succ i)) := by
  let h := ((Sequence.pass _ _ _ i).impElim ready).impElim (withinPrev lt)
  let q := peel ctx (Sequence.advanceInput h lt) (Sequence.advanceBody ready h lt)
    (d := .unary .succ i) (r.cast (moveFits (renderMove (Carry.layerEq h lt)) (.refl _)))
  have e := mapTwo TupleCode.blocks ((mapOne .pred h.conjLeft).eqTrans (subSucc d i).symmEq) h.conjRight.conjLeft
  exact q.cast (moveFits (renderMove e) (.refl _))

def narrowing : Run where
  target _ d b _ i := tail d b i
  subTarget σ := by
    simp only [tail,subFits,Quote.Embed.render,Quote.call,Carry.remaining,Carry.number,
      Pattern.substExpr,Term.subst_binary,Term.subst_unary]
  tick h lt r := narrow h.conjLeft h.conjRight.conjRight lt r

def matrixTail (ctx : Proof Δ (envOk (.unary .succ d) g)) (ready : Proof Δ (Sequence.prepared d b c))
    (r : Row Δ (.unary .succ d) g (fits (render (.binary TupleCode.blocks d b)) (number .one))) :
    Row Δ (.unary .succ d) g (fits (render b) (number (.unary .succ d))) := by
  let t := finish narrowing (.conjIntro ctx (.conjIntro ready.conjLeft ready)) (withinSelf d)
    (r.cast (moveFits (renderMove (mapTwo TupleCode.blocks (subZero d).symmEq (.refl _))) (.refl _)))
  have e := (recBase (Δ := Δ) b (.proj 0) (TupleCode.stepFor TupleCode.layer)).eqTrans (.equation (.proj 0 _))
  exact t.cast (moveFits (renderMove ((mapTwo TupleCode.blocks (diffSelf d) (.refl _)).eqTrans e)) (.refl _))

end Trace
end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
