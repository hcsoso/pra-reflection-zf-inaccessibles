import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainEmbeddedRoom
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

open PathFold.Packed PRA.Specialize
variable {i : Term n}

open Numerics.Eval.Positive (pairKey repEq payloadEq)
open TreeScan (fitsAt rendered incBound)
def sameEq (i : Term n) :
    Proof Δ (.eq (.unary AuxCode.same (pairKey i)) (Quote.Embed.Arg.s i)) := by
  let x := Term.unary .succ i
  let a := Term.unary (Source.atomP ZF.Bisimulation.same) (TreeScan.Rename.key x .zero)
  have u : Proof Δ (.eq (Quote.Embed.Arg.s i) (Arity.embedded a)) :=
    (TreeScan.renderOpen _).eqTrans (mapOne TriggerKeys.embedCode (TreeScan.Rename.translateAtom
      (Source.atomP ZF.Bisimulation.templates.equality) (Source.atomP ZF.Bisimulation.templates.membership) 0 (by decide) x .zero))
  have e := unaryComp TriggerKeys.embedCode (Source.atomP ZF.Bisimulation.same)
    (Fin.cases (pairKey i) Fin.elim0) (Δ := Δ) (.refl _)
  exact e.eqTrans u.symmEq

def rep (b : Term n) (lt : Proof Δ (Internal.lower w (.unary .succ i))) :
    Proof Δ (valid w (.binary AuxCode.rep i b)) := by
  have z := incBound (Δ := Δ) (withinOf (zeroAdd w))
  have s := TreeScan.Clauses.atomScope 0 (by decide) (incBound lt) z
  exact move (repEq _ _) (bind (joinValid
    (Bounds.transport (row _ _).symmEq (locate z))
    (move (sameEq _) (EmbeddedRoom.render s))))

def link (k x : Term n) := Term.binary AuxCode.rows k x
def grow (w i x : Term n) := Formula.imp (valid (.unary .succ w) x) (.imp (Internal.lower w i) (valid (.unary .succ w) (link i x)))

def start (w x : Term n) : Proof Δ (grow w .zero x) := by
  have e := (recBase (Δ := Δ) x (.proj 0) (AuxCode.link.apply₂ (.proj 0) (.proj 1))).eqTrans (.equation (.proj 0 _))
  exact .impIntro (.impIntro (move (PRA.under _ (PRA.under _ e)) (.logical (.premise (.succ .zero)))))

def advance (h : Proof Δ (grow w i x)) : Proof Δ (grow w (.unary .succ i) x) := by
  let H := Internal.lower w (.unary .succ i)
  let K := valid (.unary .succ w) x
  have a : Proof (H :: K :: Δ) H := assumeEq
  have p := ((PRA.under H (PRA.under K h)).impElim (.logical (.premise (.succ .zero)))).impElim (withinPrev a)
  let v := Scan.inputs i (link i x) x
  have e := (recStep (Δ := H :: K :: Δ) i x (.proj 0) (AuxCode.link.apply₂ (.proj 0) (.proj 1))).eqTrans
    (binaryComp AuxCode.link _ _ v (.equation (.proj 0 v)) (.equation (.proj 1 v)))
  exact .impIntro (.impIntro (move e (move (BodyInduction.appPair 9 AuxCode.rep (.proj 1) (slots i (link i x)))
    (joinValid (rep (link i x) (TreeScan.incBound (withinPrev a)))
      (move (.equation (.proj 1 (slots i (link i x)))) p)))))

def growAll (w i x : Term n) : Proof Δ (grow w i x) := by
  let A := grow (rise w) (.var 0) (rise x)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.imp (.eq _ _) .falsum) (.imp (.eq _ _) (.imp (.eq _ _) .falsum))) ?_ ?_
    · simp only [A,grow,link,subValid,Internal.lower,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,
        dropRise,Term.subst,Fin.cases_zero]
      exact start _ _
    · simp only [A,grow,link,subValid,Internal.lower,atSuccessor,Formula.subst,Term.subst_binary,Term.subst_unary,
        stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance (w := rise w) (x := rise x) (i := .var 0) (.logical (.premise .zero)))
  simpa only [A,grow,link,subValid,Internal.lower,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,
    dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h


def larger (h : Proof Δ (valid w x)) : Proof Δ (valid (.unary .succ w) x) := by
  have lt := withinOf (Δ := Δ) ((addSucc w .zero).eqTrans (mapOne .succ (addZero w)))
  exact scopedBy (needLive h) (extendBound (incBound lt) (slotBound h))

def least (x : Term n) : Proof Δ (valid (.unary .succ x) (rendered (Quote.Embed.Least.symbol x))) := by
  let s := ZF.Omega.scoped_leastInductive (by decide : 0 < 1)
  let c : TreeScan.Clauses.Covers Δ (.unary .succ x) 1 (fun _ => x) := fun _ _ => withinSelf _
  have h := EmbeddedRoom.render (TreeScan.Clauses.scope _ s c)
  exact move (mapOne (Source.render ZF.Bisimulation.templates)
    (Quote.Embed.Least.unfoldAt x)) h

def body (ok : Proof Δ (Uniform.admissible m x))
    (sc : Proof Δ (fitsAt (.unary .succ m) (Quote.Expose.body m x))) :
    Proof Δ (valid (.unary .succ m) (.binary AuxCode.body m x)) := by
  have deny := Bounds.transport (neg _).symmEq (larger (Signed.read ok).conjLeft)
  have core := move (payloadEq m x) (joinValid (least m) (joinValid (EmbeddedRoom.render sc) deny))
  exact move (binaryComp AuxCode.rows _ _ (slots m x) (.equation (.proj 0 _)) (.refl _))
    (((growAll _ _ _).impElim core).impElim (withinSelf m))
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
