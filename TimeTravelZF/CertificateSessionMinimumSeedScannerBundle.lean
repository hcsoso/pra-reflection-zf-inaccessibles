import TimeTravelZF.CertificateSessionMinimumSeedScannerEither
import TimeTravelZF.CertificateSessionMinimumSeedScannerGenerator
import TimeTravelZF.CertificateSessionMinimumSeedScannerSafe

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Coding Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

open Transfer


open TreeScan.Travel.Inputs.Test (termEq)
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
namespace Safe

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open ScanTable
open Template (Ambient Row)
open SeedSymbols (either)

open TreeScan.Travel (pair fst snd)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate (leftField rightField)
namespace Bundle
variable {x y x' y' w g a b c : Term n}

def mapBinary (f : Term n) (l : Proof Δ (.eq x x')) (r : Proof Δ (.eq y y')) :
    Proof Δ (.eq (PathCode.binary f x y) (PathCode.binary f x' y')) :=
  Template.pairMove 3 (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode l (mapTwo .nodeCode r (.refl _))))

def mapBranch {z z' : Term n} (l : Proof Δ (.eq x x')) (r : Proof Δ (.eq y y'))
    (s : Proof Δ (.eq z z')) :
    Proof Δ (.eq (PathCode.branch x y z) (PathCode.branch x' y' z')) :=
  Template.pairMove 3 (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode l (mapTwo .nodeCode r (mapTwo .nodeCode s (.refl _)))))

def mapEither (l : Proof Δ (.eq x x')) (r : Proof Δ (.eq y y')) :
    Proof Δ (.eq (PathCode.either 3 x y) (PathCode.either 3 x' y')) :=
  mapBranch (mapBranch (mapBinary _ l (.refl _))
    (mapBranch (mapBinary _ (.refl _) l) (.refl _) (.refl _)) (.refl _)) r (.refl _)

def mapHit {a' b' c' : Term n} (l : Proof Δ (.eq x x'))
    (ha : Proof Δ (.eq a a')) (hb : Proof Δ (.eq b b')) (hc : Proof Δ (.eq c c')) :
    Proof Δ (.eq (hit x a b c) (hit x' a' b' c')) :=
  Template.pairMove 1 (Template.pairMove 1 (.refl _) (mapTwo .nodeCode l
    (mapTwo .nodeCode ha (mapTwo .nodeCode hb (mapTwo .nodeCode hc (.refl _)))))) (.refl _)

def X (t : Term n) := fst t
def Y (t : Term n) := fst (snd t)
def A (t : Term n) := fst (snd (snd t))
def B (t : Term n) := fst (snd (snd (snd t)))
def C (t : Term n) := fst (snd (snd (snd (snd t))))
def G (t : Term n) := snd (snd (snd (snd (snd t))))

def input (w t : Term n) :=
  Formula.conj (envOk w (G t)) (.conj (symbolOk (.numeral 3) (X t))
    (.conj (symbolOk (.numeral 3) (Y t))
      (.conj (expression w (A t)) (.conj (expression w (B t)) (expression w (C t))))))

def out (t : Term n) :=
  arrow (hit (Y t) (A t) (B t) (C t)) (hit (PathCode.either 3 (X t) (Y t)) (A t) (B t) (C t))

def pre := input (.var (n := 2) 0) (.var 1)

def template : Row [pre] (.var 0) (G (.var 1)) (out (.var 1)) := by
  have h : Proof [pre] pre := .logical (.premise .zero)
  have i := h.conjRight
  have j := i.conjRight
  have k := j.conjRight
  exact eitherRule (ClaimCode.Path.fromEnv h.conjLeft) true i.conjLeft j.conjLeft
    k.conjLeft k.conjRight.conjLeft k.conjRight.conjRight

def pack (x y a b c g : Term n) := pair x (pair y (pair a (pair b (pair c g))))

def one (n : Nat) := Pattern.expr (fun j : Fin 0 => Fin.elim0 j) (.one (n := 0)) (n := n)

theorem subOne (σ : Fin m → Term n) : (one m).subst σ = one n := by
  change (appCode .one (.numeral (program .succ)) (cons
    (appCode .zero (.numeral (program (.zero 0))) .zero) .zero)).subst σ = _
  simp only [appCode,cons,Term.subst_binary,Term.subst_one,Term.subst_zero,numberSubst]
  rfl

theorem subHit (σ : Fin m → Term n) (x a b c : Term m) :
    (hit x a b c).subst σ = hit (x.subst σ) (a.subst σ) (b.subst σ) (c.subst σ) := by
  change (equals (apply3 x a b c) (one m)).subst σ =
    equals (apply3 _ _ _ _) (one n)
  simp only [equals,apply3,appCode,cons,Term.subst_binary,Term.subst_zero,Term.subst_one,numberSubst,subOne]

theorem subOut (σ : Fin m → Term n) (t : Term m) :
    (out t).subst σ = out (t.subst σ) := by
  simp only [out,arrow,subHit,PathCode.either,PathCode.guard,PathCode.branch,PathCode.binary,
    GateCode.threeArgs,GateCode.app,cons,X,Y,A,B,C,fst,snd,Term.subst_binary,
    Term.subst_unary,numberSubst]

def liftRight (ctx : Proof Δ (envOk w g))
    (u : Proof Δ (symbolOk (.numeral 3) x)) (v : Proof Δ (symbolOk (.numeral 3) y))
    (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b)) (hc : Proof Δ (expression w c))
    (p : Row Δ w g (hit y a b c)) :
    Row Δ w g (hit (PathCode.either 3 x y) a b c) := by
  let t := pack x y a b c g
  have e : Proof Δ (.eq t (pair x (pair y (pair a (pair b (pair c g)))))) := .refl _
  have fx := leftField e
  have fy := leftField (rightField e)
  have fa := leftField (rightField (rightField e))
  have fb := leftField (rightField (rightField (rightField e)))
  have last := rightField (rightField (rightField (rightField e)))
  have fc := leftField last
  have fg := rightField last
  let σ := Scan.slots w t
  have h : Proof Δ (pre.subst σ) := by
    simp only [pre,input,envOk,symbolOk,expression,X,Y,A,B,C,G,fst,snd,Formula.subst,
      Term.subst_binary,Term.subst_unary,Term.subst_one,numberSubst,Term.subst]
    exact .conjIntro ((mapTwo Context.valid fg (.refl w)).eqTrans ctx)
      (.conjIntro (SeedSymbols.move fx u) (.conjIntro (SeedSymbols.move fy v)
        (.conjIntro (moveExpr fa ha) (.conjIntro (moveExpr fb hb) (moveExpr fc hc)))))
  have r := template.runAt σ h
  simp only [subOut,G,snd,Term.subst_unary,Term.subst] at r
  have eq := Template.pairMove 3 (mapHit fy fa fb fc) (mapHit (mapEither fx fy) fa fb fc)
  have h₁ := r.eqTrans (mapTwo .nodeCode (.refl w) (mapTwo .nodeCode fg eq))
  have ok := applicationOk (SeedSymbols.either u v) (consArgs ha (consArgs hb (consArgs hc (nilArgs w))))
  exact ⟨_,applyRow ctx (equalsOk ok (Pattern.exprProof _ (fun j => Fin.elim0 j) .one)) h₁ p.check⟩

end Bundle
end Safe
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
