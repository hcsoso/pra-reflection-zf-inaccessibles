import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineWidthLeast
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

open ObjectWalk.DiagonalRead (ones getMark)
open Quote.Embed (Arg.rep)

def rowAt (i d : Term n) : Proof Δ (accepts (.unary .succ d) (joinCode 5 (Literal.numeral i) .zero)) := by
  let A := Aux.F.row (.var 0) 0
  refine ObjectWalk.DiagonalRead.write
    (Literal.scope (ProofTree.Depth.beginSlots _ ObjectWalk.Joint.probe (ones (.unary .succ d)) ?_)
      i 0 A (o := 1) (by decide) (withinSelf _))
  intro j hj
  have b : Proof Δ (Internal.lower (.unary .succ d) .one) := incBound (withinOf (zeroAdd d))
  have e := (getMark (extendBound b (Raise.numeralLe (j+1) 1 hj))).symmEq
  exact Occurrence.transport e e ObjectWalk.Joint.probeOne

def argFits (a : Term n) (lt : Proof Δ (Internal.lower d (.unary .succ i))) :
    Proof Δ (accepts d (Quote.Embed.Arg.rep a i)) := by
  have sc : Proof Δ (fitsAt (.unary .succ d) (joinCode 0 (.unary .succ i) .zero)) :=
    Clauses.atomScope 0 (by decide) (incBound lt) (incBound (withinOf (zeroAdd d)))
  exact WidthScan.Capped.closeBinder (ObjectWalk.DiagonalRead.join (rowAt a d)
    (WidthScan.Compiler.render sc))

def proveBound (ctx : Proof Δ (envOk w g)) (lt : Proof Δ (Internal.lower d (.unary .succ i))) :
    Row Δ w g (Pattern.form (direct (four (number d) (number i) a a))
      (Internal.lower (.var 0) (.unary .succ (.var 1)))) := by
  let v := Scan.slots d i
  let l := Term.unary .succ (.var (n := 2) 1)
  let z := Term.binary .add l (.binary .sub (.var 0) l)
  have h := Quote.Embed.Arg.evaluate ctx v z
  simp only [z,l,Term.subst_binary,Term.subst_unary] at h
  have e : Proof Δ (.eq (.binary .add (.unary .succ (v 1)) (.binary .sub (v 0) (.unary .succ (v 1)))) d) := lt
  let t := Quote.cast h (.refl _) (mapOne Target.numerals e)
  let u := four (number d) (number i) a a
  have eq : Pattern.expr (Quote.nums v) z = Pattern.expr u
      (.binary .add (.unary .succ (.var 1)) (.binary .sub (.var 0) (.unary .succ (.var 1)))) := by
    change Pattern.expr (Scan.slots (Pattern.expr u (.var 0)) (Pattern.expr u (.var 1))) z = _
    rw [exprPair]
    simp only [z,l,Term.subst_binary,Term.subst_unary]
    rfl
  let p : Row Δ w g (equals (Pattern.expr (Quote.nums v) z) (number d)) := t.row
  rw [eq] at p
  exact p

def paramAt (ctx : Proof Δ (envOk w g)) (ha : Proof Δ (expression w a))
    (lt : Proof Δ (Internal.lower d (.unary .succ i))) :
    Row Δ w g (fits (Quote.Embed.Arg.value a i) (number d)) := by
  let v := four (number d) (number i) a a
  have ok : ∀ j, Proof Δ (expression w (v j)) :=
    Fin.cases (numeralOk _ _) (Fin.cases (numeralOk _ _) (Fin.cases ha (Fin.cases ha (fun j => Fin.elim0 j))))
  let r := Quote.Embed.Arg.rep (.var (n := 4) 2) (.var 1)
  have law : Proof [] (.imp (Internal.lower (.var 0) (.unary .succ (.var 1))) (accepts (.var 0) r)) :=
    .impIntro (argFits _ (.logical (.premise .zero)))
  have h := via ctx ok (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv ctx) law)
    (proveBound (a := a) ctx lt)
  have eq : Quote.Embed.Arg.value a i = Pattern.expr v r := by
    change Pattern.expr (Scan.slots (Pattern.expr v (.var 2)) (Pattern.expr v (.var 1)))
      (Quote.Embed.Arg.rep (.var 0) (.var 1)) = _
    rw [exprPair]
    simp only [r,Quote.Embed.Arg.rep,Quote.Embed.Arg.s,GroupCode.pattern,Literal.numeral,rendered,
      tagTerm,joinCode,Pattern.substNum,Term.subst_binary,Term.subst_unary,Term.subst_zero]
    rfl
  rw [eq]
  exact (congrArg (Row Δ w g) (fitsEq v r (.var 0))).mpr h

def argument (ctx : Proof Δ (envOk (.unary .succ d) g)) (lt : Proof Δ (Internal.lower d (.unary .succ i))) :
    Row Δ (.unary .succ d) g (fits (.unary GroupCode.argP i) (number (.unary .succ d))) := by
  have ha : Proof Δ (expression (.unary .succ d) (GroupCode.param i)) := variableOk (incBound lt)
  let r := paramAt ctx ha (incBound (withinPrev lt))
  let l := Quote.Embed.Arg.endLink ctx i ha
  exact (moveLink ctx (numeralOk _ _) (Quote.Embed.sym ctx l) r).cast
    (moveFits (Groups.argEq i).symmEq (.refl _))

def joined (ctx : Proof Δ (envOk w g)) (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b))
    (l : Row Δ w g (fits a (number d))) (r : Row Δ w g (fits b (number d))) :
    Row Δ w g (fits (GroupCode.join a b) (number d)) := by
  let v := four a b (number d) a
  have ok : ∀ j, Proof Δ (expression w (v j)) :=
    Fin.cases ha (Fin.cases hb (Fin.cases (numeralOk _ _) (Fin.cases ha (fun j => Fin.elim0 j))))
  have law : Proof (n := 4) [] (.imp (accepts (.var 2) (.var 0))
      (.imp (accepts (.var 2) (.var 1)) (accepts (.var 2) (joinCode 9 (.var 0) (.var 1))))) :=
    .impIntro (.impIntro (ObjectWalk.DiagonalRead.join (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero))))
  let z := liftTwo ctx ok law
    ((congrArg (Row Δ w g) (fitsEq v (.var 0) (.var 2))).mp l)
    ((congrArg (Row Δ w g) (fitsEq v (.var 1) (.var 2))).mp r)
  have e : fits (joint a b) (number d) =
      Pattern.form (direct v) (accepts (.var 2) (joinCode 9 (.var 0) (.var 1))) := by
    change fits (joint (Pattern.expr v (.var 0)) (Pattern.expr v (.var 1))) (Pattern.expr v (.var 2)) = _
    rw [jointEq,fitsEq]
  exact ((congrArg (Row Δ w g) e).mpr z).cast (moveFits (jointCode a b).symmEq (.refl _))

def growing : Run where
  target _ d b _ i := fits (.binary GroupCode.rows i b) (number (.unary .succ d))
  subTarget σ := by simp only [subFits,number,Term.subst_binary,Term.subst_unary]
  tick h lt r := by
    let ctx := h.conjLeft
    let hb := h.conjRight.conjRight.conjLeft
    let rightOk := ((Groups.prove _ _ _).impElim hb).impElim (incBound (withinPrev lt))
    let z := joined ctx (Groups.argOk (incBound lt)) rightOk (argument ctx lt) r
    exact z.cast (moveFits (Groups.stepEq _ _).symmEq (.refl _))

def rowsFit (ctx : Proof Δ (envOk (.unary .succ d) g)) (hb : Proof Δ (expression (.unary .succ d) b))
    (h : Row Δ (.unary .succ d) g (fits b (number (.unary .succ d)))) :
    Row Δ (.unary .succ d) g (fits (.binary GroupCode.rows d b) (number (.unary .succ d))) := by
  have e := (recBase (Δ := Δ) b (.proj 0) (GroupCode.step GroupCode.argP GroupCode.joinP)).eqTrans
    (.equation (.proj 0 _))
  exact finish growing (.conjIntro ctx (.conjIntro hb (.conjIntro hb hb))) (withinSelf d)
    (h.cast (moveFits e.symmEq (.refl _)))

end Trace
end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
