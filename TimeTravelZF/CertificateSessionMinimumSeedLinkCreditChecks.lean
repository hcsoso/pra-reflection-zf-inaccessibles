import TimeTravelZF.CertificateSessionMinimumSeedLinkCreditArithmetic

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.Root
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open ClaimCode TreeScan
open Template (Row pairMove)
open ClaimCode.Matching (linksAt numbers)
open ClaimCode.Path (fromEnv packed component componentOk)
open ClaimCode.Path.ArithmeticRead (directValid)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n : Nat} {Δ : List (Formula n)} {w g m i j k p d x y : Term n}
set_option maxHeartbeats 1250000

open ClaimCode.Path.ArithmeticRead (Equality accepted)
open ClaimCode.Path (raised projectLow projectPlus)
open Translation (split)
open Walk (Action)
open TreeScan.Travel (fst snd pair)
open Bounds (inTerm inAtom inForm)
open SeedDescent.DepthFold (Blueprint Contract Check)
variable {a b t z q : Term n} {back : Bool}

namespace Scope

open ClaimCode.Path.ArithmeticRead.Logic (transfer Link openLink retarget formMove)
open SeedDescent.DepthFold (four)
open ClaimCode.Path.ArithmeticRead (extract)

/-- The common slot carries both the launch arity and the current object
context. At this stage only terms and atoms are traversed. -/
def termLaw (back : Bool) (r d x p : Term n) :=
  Formula.imp (envOk (widthAt (fst r) d) (snd r))
    (accepted (widthAt (fst r) d) (snd r) (readTerm back (fst r) d x)
      (readTerm (!back) (fst r) d x) p)

def atomLaw (back : Bool) (r d x p : Term n) :=
  Formula.imp (envOk (widthAt (fst r) d) (snd r))
    (transfer (widthAt (fst r) d) (snd r) (atom back (fst r) d x)
      (atom (!back) (fst r) d x) p)

def termCheck (back : Bool) : Check :=
  ⟨termLaw back (.var 0) (.var 1) (.var 2) (.var 3),
    .imp (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))⟩

def atomCheck (back : Bool) : Check :=
  ⟨atomLaw back (.var 0) (.var 1) (.var 2) (.var 3),
    .imp (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))⟩

def tests (back : Bool) : Contract :=
  ⟨termCheck back,atomCheck back,⟨.eq .one .one,.eq _ _⟩⟩

theorem subTerm {l : Nat} (σ : Fin n → Term l) (back : Bool) :
    (readTerm back m d x).subst σ = readTerm back (m.subst σ) (d.subst σ) (x.subst σ) := by
  cases back <;> simp only [readTerm,Action.term,Action.mode,Translation.arithmetic,
    TupleSyntax.arithmetic,Walk.left,Walk.value,Walk.ordinary,Walk.parameter,subTuple,Bool.false_eq_true,ite_false,ite_true,
    Term.subst_unary,Term.subst_binary,Term.subst_ternary]

theorem subAtom {l : Nat} (σ : Fin n → Term l) (back : Bool) :
    (atom back m d x).subst σ = atom back (m.subst σ) (d.subst σ) (x.subst σ) := by
  cases back <;> simp only [atom,Action.form,Action.formulaMode,Translation.atomic,
    TupleSyntax.atomic,Walk.value,subTuple,Bool.false_eq_true,ite_false,ite_true,
    Term.subst_binary,Term.subst_ternary]

theorem termAccept (back : Bool) (r d x p : Term n) :
    ((tests back).term.accepts r d x p) = termLaw back r d x p := by
  simp only [tests,termCheck,Check.accepts,termLaw,envOk,widthAt,baseWidth,Descent.room,
    fst,snd,Path.ArithmeticRead.accepted,expression,Assembly.checked,seq,equals,cons,Formula.subst,subTerm,
    Term.subst_binary,Term.subst_unary,Term.subst_one]
  rfl

theorem atomAccept (back : Bool) (r d x p : Term n) :
    ((tests back).atom.accepts r d x p) = atomLaw back r d x p := by
  simp only [tests,atomCheck,Check.accepts,atomLaw,envOk,widthAt,baseWidth,Descent.room,
    fst,snd,transfer,well,Assembly.checked,seq,arrow,cons,Formula.subst,subAtom,
    Term.subst_binary,Term.subst_unary,Term.subst_one,numberSubst]
  rfl

def previous {r : Term n} (ctx : Proof Δ (envOk (widthAt (fst r) d) (snd r)))
    (h : Proof Δ ((tests back).term.accepts r d x p)) :
    Terms Δ back (fst r) (snd r) d x := by
  rw [termAccept] at h
  exact extract (h.impElim ctx)

structure Derivation (guard : Formula 6) (out : Check) (x : Term 6) where
  code : Term 6
  check : Proof [] (Contract.clause guard out x code)

def context := envOk (widthAt (fst (.var (n := 6) 0)) (.var 1)) (snd (.var 0))
def guards (u : Formula 6) := [context,u]
def localCtx (u : Formula 6) : Proof (guards u) context := .logical (.premise .zero)
def localInput (u : Formula 6) : Proof (guards u) u := .logical (.premise (.succ .zero))

def termDerivation {u : Formula 6} {a : Term 6}
    (s : Terms (guards u) back (fst (.var 0)) (snd (.var 0)) (.var 1) a) :
    Derivation u (tests back).term a := by
  refine ⟨s.proof.code, .impIntro ?_⟩
  rw [termAccept]
  exact .impIntro (Equality.accept s)

def atomDerivation {u : Formula 6} {a : Term 6}
    (s : Relation (guards u) back (fst (.var 0)) (snd (.var 0)) (.var 1) a) :
    Derivation u (tests back).atom a := by
  refine ⟨s.proof.code, .impIntro ?_⟩
  rw [atomAccept]
  exact .impIntro (Link.accept s)

end Scope

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.Root
