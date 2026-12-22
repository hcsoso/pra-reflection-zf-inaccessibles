import TimeTravelZF.CertificateSessionMinimumSeedWalkAtoms
import TimeTravelZF.CertificateSessionMinimumSeedDenotationScope
import TimeTravelZF.CertificatePackedDirect
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FormLink
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan (tagTerm joinCode)
open Template (Row pairMove)
open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SourceProgram.Checked (normalized combine)
variable {n : Nat} {Δ : List (Formula n)} {w g r s u v d a b c e x y : Term n}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200

open SourceProgram (value valueOk)
open SourceProgram.Checked.AllowanceRead (target)
open TermLink (raiseMove raiseTag raisePair raiseOk standardTag standardMove)
open Bounds (inForm inAtom inTerm)
open Translation (split)
open Script.Scan (needLive)
variable {m : Term n}

open SeedDescent.DepthFold (Check Blueprint Contract four)
open TreeScan.Travel (fst snd)
open ClaimCode.Matching (numbers)
variable {p q : Term n}

theorem subLinked {k : Nat} (σ : Fin n → Term k) :
    (linked r s u v d a b).subst σ =
      linked (r.subst σ) (s.subst σ) (u.subst σ) (v.subst σ) (d.subst σ) (a.subst σ) (b.subst σ) := by
  unfold linked
  rw [PathFold.Packed.Rename.plain]
  have eq : (fun i => (args r s u v d a b i).subst σ) =
      args (r.subst σ) (s.subst σ) (u.subst σ) (v.subst σ) (d.subst σ) (a.subst σ) (b.subst σ) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))))))) i
  rw [eq]

theorem subGoal {k : Nat} (σ : Fin n → Term k) :
    (goal r s u v d x).subst σ =
      goal (r.subst σ) (s.subst σ) (u.subst σ) (v.subst σ) (d.subst σ) (x.subst σ) := by
  simp only [goal,subLinked,SourceProgram.Checked.AllowanceRead.target,Walk.raised,translated,SourceProgram.value,appCode,Pattern.substCons,
    Pattern.substNum,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one]

namespace Task

def ctx (m : Term n) := fst (snd m)
def old (m : Term n) := fst (snd (snd m))
def left (m : Term n) := fst (snd (snd (snd m)))
def right (m : Term n) := snd (snd (snd (snd m)))
def fresh (m : Term n) := numbers (Uniform.Fields.Root.frame (fst m))
def width (m : Term n) := wide (fst m)
def ready (m : Term n) :=
  Formula.conj (envOk (width m) (ctx m))
    (.conj (expression (width m) (old m))
      (.conj (expression (width m) (left m)) (expression (width m) (right m))))
def scope (h : Proof Δ (ready m)) :=
  TermLink.rootScope h.conjLeft h.conjRight.conjLeft

def inputs (h : Proof Δ (ready m)) (d : Term n) :
    Inputs Δ (width m) (ctx m) (left m) (right m) (old m) (fresh m) (target d) :=
  ⟨h.conjLeft,h.conjRight.conjRight.conjLeft,h.conjRight.conjRight.conjRight,
    h.conjRight.conjLeft,(scope h).hv,numeralOk _ _⟩

inductive Kind | term | atom | form

def guard : Kind → Term n → Term n → Term n → Formula n
  | .term, m, d, x => inTerm (SeedDescent.room m d) x
  | .atom, m, d, x => inForm (SeedDescent.room m d) (cons .zero x)
  | .form, m, d, x => inForm (SeedDescent.room m d) x

def targetAt : Kind → Term n → Term n → Term n → Term n
  | .term, m, d, x => TermLink.goal d (old m) (fresh m) x
  | .atom, m, d, x => goal (left m) (right m) (old m) (fresh m) d (cons .zero x)
  | .form, m, d, x => goal (left m) (right m) (old m) (fresh m) d x

def claim (k : Kind) (m d x p : Term n) :=
  Formula.imp (.conj (ready m) (guard k m d x)) (checked p (width m) (ctx m) (targetAt k m d x))

def test (k : Kind) : Check where
  formula := claim k (.var 0) (.var 1) (.var 2) (.var 3)
  plain := by
    cases k <;> exact .imp (.conj (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))
      (.imp (.eq _ _) .falsum)) (.eq _ _)

def contract : Contract := ⟨test .term,test .atom,test .form⟩

set_option linter.unusedSimpArgs false in
theorem subClaim {j : Nat} (k : Kind) (σ : Fin n → Term j) :
    (claim k m d x p).subst σ = claim k (m.subst σ) (d.subst σ) (x.subst σ) (p.subst σ) := by
  cases k <;> simp only [claim,guard,targetAt,ready,checked,seq,envOk,expression,
    inTerm,inForm,Bounds.valid,Bounds.fitsWidth,Script.Scan.nonzeroTerm,Script.Scan.scopeValue,
    SeedDescent.room,Formula.neg,subGoal,TermLink.subGoal,fresh,ctx,width,wide,old,left,right,
    ClaimCode.Matching.Rebuild.subNumbers,Uniform.Fields.Root.frame,Uniform.Fields.Root.subVec,
    fst,snd,Formula.subst,Pattern.substCons,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst_one]

theorem atTest (k : Kind) (m d x p : Term n) :
    (test k).accepts m d x p = claim k m d x p := by
  unfold Check.accepts test
  rw [subClaim]
  rfl

def obtainRow {k : Kind} (h : Proof Δ ((test k).accepts m d x p))
    (r : Proof Δ (ready m)) (ok : Proof Δ (guard k m d x)) :
    Row Δ (width m) (ctx m) (targetAt k m d x) := by
  rw [atTest] at h
  exact ⟨p,h.impElim (.conjIntro r ok)⟩

end Task
end TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FormLink
