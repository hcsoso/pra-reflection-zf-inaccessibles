import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineAritySigned
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity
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

open BodyInduction (holds Closed)
open TreeScan (rendered)
open Quote.Embed (image translated)
open ZF.Bisimulation
def pureTest := TreeScan.Travel.Inputs.Test.code (valid (.var (n := 2) 0) (.var 1))
theorem pureSub (w x : Term n) :
    (valid (.var (n := 2) 0) (.var 1)).subst (slots w x) = valid w x := by
  simp only [valid,Bounds.valid,fitsWidth,scopeValue,nonzeroTerm,Formula.neg,Formula.subst,
    Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_zero,Term.subst_one]
  rfl

def write (h : Proof Δ (valid w x)) : Proof Δ (holds pureTest w x) := by
  rw [← pureSub] at h
  exact (TreeScan.Travel.Inputs.Test.correct (slots w x)
    (A := valid (.var 0) (.var 1)) (.imp (.eq _ _) .falsum)).give h

def read (h : Proof Δ (holds pureTest w x)) : Proof Δ (valid w x) := by
  rw [← pureSub]
  exact (TreeScan.Travel.Inputs.Test.correct (slots w x)
    (A := valid (.var 0) (.var 1)) (.imp (.eq _ _) .falsum)).take h

def embedded (x : Term n) := Term.unary TriggerKeys.embedCode x
def embedTest := pureTest.apply₂ (.proj 0 : Program 2) (TriggerKeys.embedCode.apply₁ (.proj 1))

def embedEq (w x : Term n) :
    Proof Δ (.eq (.binary embedTest w x) (.binary pureTest w (embedded x))) :=
  binaryComp pureTest _ _ (slots w x) (.equation (.proj 0 _))
    (unaryComp TriggerKeys.embedCode _ _ (.equation (.proj 1 _)))

def embedRead (h : Proof Δ (holds embedTest w x)) : Proof Δ (valid w (embedded x)) :=
  read ((embedEq _ _).symmEq.eqTrans h)

def embedWrite (e : Proof Δ (.eq (embedded x) y)) (h : Proof Δ (valid w y)) : Proof Δ (holds embedTest w x) :=
  (embedEq _ _).eqTrans (write (move e h))

def closed : Closed embedTest where
  eq w x y := embedWrite (TreeScan.Rename.embedAtom 0 (by decide) x y) (atom (atom0 _) w)
  mem w x y := embedWrite (TreeScan.Rename.embedAtom 1 (by decide) x y) (atom (atom1 _) w)
  neg h := embedWrite (TreeScan.embedNeg _) (Bounds.transport (neg _).symmEq (embedRead h))
  conj h r := embedWrite (TreeScan.embedJoin _ _) (joinValid (embedRead h) (embedRead r))
  ex h := embedWrite (TreeScan.embedExists _) (Bounds.transport (obj _).symmEq (embedRead h))

def least (w x : Term n) : Proof Δ (valid w (rendered (Quote.Embed.Least.symbol x))) :=
  move (TreeScan.renderOpen _) (embedRead (Quote.Embed.imageRead
    (Quote.Embed.Least.closed (image closed) w x)))

def matrix (ok : Proof Δ (Uniform.admissible m x)) :
    Proof Δ (valid m (rendered (Quote.Expose.body m x))) :=
  move (TreeScan.renderOpen _) (embedRead (translated closed m ok))

def sameAt (w i : Term n) : Proof Δ (valid w (.unary AuxCode.same (pair (.unary .succ i) .zero))) := by
  let a := pair (.unary .succ i) .zero
  have e := unaryComp TriggerKeys.embedCode (Source.atomP ZF.Bisimulation.same)
    (Fin.cases a Fin.elim0) (Δ := Δ) (.refl _)
  exact move e (embedRead (BodyInduction.move
    (TreeScan.Rename.substituteTemplate _ same_scoped (.unary .succ i) .zero)
    (Quote.Embed.fixed closed w _ _)))

def joined {f g : Program 2} {ρ : Fin 2 → Term n}
    (h : Proof Δ (valid w (.app f ρ))) (k : Proof Δ (valid w (.app g ρ))) :
    Proof Δ (valid w (.app (AuxCode.join f g) ρ)) :=
  move (BodyInduction.appPair 9 f g ρ) (joinValid h k)

def payload (ok : Proof Δ (Uniform.admissible m x)) :
    Proof Δ (valid m (.binary AuxCode.payload m x)) := by
  let v := slots m x
  have e : Proof Δ (.eq (.app (.proj 0) v) m) := .equation (.proj 0 v)
  have l := unaryComp AuxCode.least _ v e
  have l' := unaryComp (Source.render templates) EmbeddedCode.leastZF (Fin.cases m Fin.elim0) (Δ := Δ) (.refl _)
  have m' := unaryComp (Source.render templates) (ArithmeticTranslation.bodyAt valuePair) v (Δ := Δ) (.refl _)
  have u := binaryComp AuxCode.signed _ _ v (Δ := Δ) (.equation (.proj 1 v)) (.equation (.zero v))
  exact joined (move (l.eqTrans l') (least m m)) (joined (move m' (matrix ok))
    (move (wrapAt 8 u) (Bounds.transport (neg _).symmEq (signedValid ok))))

def rep (b : Term n) (lt : Proof Δ (Internal.lower w (.unary .succ x))) :
    Proof Δ (valid w (.binary AuxCode.rep x b)) := by
  let v := slots x b
  have i : Proof Δ (.eq (.app (.proj 0) v) x) := .equation (.proj 0 v)
  have z : Proof Δ (.eq (.app (.zero 2) v) .zero) := .equation (.zero v)
  have ev := wrapAt 5 (binaryComp .pairCode _ _ v (wrapAt 0 i) z)
  have ea := binaryComp .pairCode _ _ v (unaryComp .succ _ v i) z
  have sc : Proof Δ (valid w (split (.numeral 5) (cons .zero x) .zero)) :=
    Bounds.transport ((row _ _).eqTrans (Bounds.varEq x)).symmEq
      (scopedBy (.succNotZero _) (TreeScan.incBound lt))
  exact move (wrapAt 10 (.refl _)) (Bounds.transport (obj _).symmEq
    (joined (move ev sc) (move (unaryComp AuxCode.same _ v ea) (sameAt w x))))

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity
