import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineArgEnd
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

open Quote (Link call)
open TupleCode (first rest)
open Sequence (state)
namespace Inherit
variable {s : Term n}

open Quote.Embed (Arg.value)
open SourceProgram.Checked.AllowanceRead (target)
open Quote.Embed

def argument : Family where
  value := Arg.value
  left _ _ x _ := x
  right _ _ x _ := x
  subValue σ := by
    simp only [Arg.value,Pattern.substExpr,SourceProgram.Checked.AllowanceRead.target]
    rw [Carry.slotsSub,Term.subst_unary]
  subPermit _ := rfl
  valid h i := Pattern.exprProof _ (Arg.ok h i) _
  link ctx h _ i := Arg.liftLink ctx h i

theorem startEq (v : Fin 4 → Term n) :
    Pattern.expr v (Arg.rep (.var 0) .zero) =
    Pattern.expr (Scan.slots (Pattern.expr v (.var 0)) (Pattern.expr v .zero)) (Arg.rep (.var 0) (.var 1)) := by
  rw [exprPair]
  simp only [Arg.rep,Arg.s,GroupCode.pattern,Literal.numeral,rendered,tagTerm,joinCode,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Pattern.substNum]
  rfl

def initialLink (env : Proof Δ (envOk w g)) (v : Fin 4 → Term n) (hv : ∀ j, Proof Δ (expression w (v j))) :
    Link Δ w g (Pattern.expr v (Literal.rep (.var 0) 0)) (Arg.value (v 0) .zero) := by
  have h := Quote.fixed env hv (Arg.zero (.var 0))
  rw [startEq] at h
  have e : ∀ j, Proof Δ (.eq (Scan.slots (Pattern.expr v (.var 0)) (Pattern.expr v .zero) j)
    (Scan.slots (v 0) (SourceProgram.Checked.AllowanceRead.target .zero) j)) :=
    Fin.cases (.refl _) (Fin.cases Quote.quoteZero.symmEq (fun j => Fin.elim0 j))
  exact Quote.cast h (.refl _) (Carry.exprMove e _)

def initialArg (env : Proof Δ (envOk w g)) (hi : Proof Δ (expression w i))
    (hb : Proof Δ (expression w b)) (hc : Proof Δ (expression w c)) :
    Row Δ w g (has (Arg.value i .zero) (TupleCode.build i b c)) := by
  let v := four i b c i
  have ok : ∀ j, Proof Δ (expression w (v j)) :=
    Fin.cases hi (Fin.cases hb (Fin.cases hc (Fin.cases hi (fun j => Fin.elim0 j))))
  let t := Tuple.extendCtx (.var (n := 4) 0) (.var 1) (.var 2)
  let a := Literal.rep (.var (n := 4) 0) 0
  have h : Proof [] (present t a) := presentHead _ _
  have r := (congrArg (Row Δ w g) (hasEq v a t)).mpr
    (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv env) h)
  exact Least.changeHas env (Pattern.exprProof v ok t) (initialLink env v ok) r

def hitAt (env : Proof Δ (envOk (.unary .succ d) g))
    (ready : Proof Δ (Sequence.prepared d b c)) (lt : Proof Δ (Internal.lower d (.unary .succ i))) :
    Row Δ (.unary .succ d) g (has (.unary GroupCode.argP i) (Carry.current d b c d)) := by
  let j := Term.binary .sub d (.unary .succ i)
  let t := Term.binary .sub d i
  have e : Proof Δ (.eq (.binary .add t i) d) := (addComm _ _).eqTrans (withinPrev lt)
  have low := TreeScan.replaceBound (.refl _) (posDiff lt) (withinOf e)
  let h := ((Sequence.pass d b c j).impElim ready).impElim (withinPrev low)
  let f := h.conjLeft.eqTrans (turn lt)
  let hi := Sequence.advanceInput h low
  have eq : Proof Δ (.eq (TupleCode.input (state d b c j)) (GroupCode.param i)) :=
    mapTwo .nodeCode (.refl _) f
  have ha := moveExpr eq.symmEq hi
  let r := initialArg env ha (Sequence.advanceBody ready h low) h.conjRight.conjRight
  have ec := (Carry.moveCurrent (b := b) (c := c) (d := d) (posDiff lt)).eqTrans (Carry.advanceCtx _ _ _ _)
  let v := four (GroupCode.param i) (TupleCode.body (state d b c j)) (TupleCode.ctx (state d b c j)) (GroupCode.param i)
  have ea : Proof Δ (.eq (Carry.current d b c t) (TupleCode.build (GroupCode.param i)
      (TupleCode.body (state d b c j)) (TupleCode.ctx (state d b c j)))) := ec.eqTrans
    (Carry.exprMove (z := v) (Fin.cases eq (Fin.cases (.refl _) (Fin.cases (.refl _)
      (Fin.cases eq (fun j => Fin.elim0 j))))) _)
  have init : Proof Δ (start argument g (GroupCode.param i) d b c t .zero) :=
    .conjIntro env (.conjIntro ha (.conjIntro ready (.conjIntro (withinOf e) (.refl _))))
  have r' := finish argument init (TreeScan.replaceBound (.refl _) e.symmEq (withinSelf d))
    (r.cast (moveHas (.refl _) ea.symmEq))
  let hc := (((Sequence.pass d b c d).impElim ready).impElim (withinSelf _)).conjRight.conjRight
  let m := Least.changeHas env hc (Quote.Embed.sym env (Arg.endLink env i ha))
    (r'.cast (moveHas (.refl _) (Carry.moveCurrent e)))
  exact m.cast (moveHas (Groups.argEq i).symmEq (.refl _))

def hits (env : Proof Δ (envOk (.unary .succ d) g))
    (ready : Proof Δ (Sequence.prepared d b c)) :
    Sweep.initialHits Δ g d (Carry.current d b c d) := by
  let H := Internal.lower (rise d) (.unary .succ (.var 0))
  have e : rise (Carry.current d b c d) = Carry.current (rise d) (rise b) (rise c) (rise d) := by
    rw [← into]
    simp only [Carry.current,TupleCode.ctx,Sequence.state,TupleCode.first,TupleCode.rest,
      Sequence.push,cons,Term.subst_unary,Term.subst_binary,Term.subst_zero,into]
  unfold Sweep.initialHits
  rw [e]
  exact hitAt (PRA.under H (Sweep.liftEnv env)) (PRA.under H (Sweep.liftReady ready)) (.logical (.premise .zero))

def inputs (k : Nat) (ctx : Proof hypotheses (envOk width G)) :
    Sweep.initialHits hypotheses G (.var 0) (GroupCode.log k) :=
  hits ctx (Sequence.preparedAt k)

end Inherit
end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
