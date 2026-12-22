import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineOpenDescent
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentAssemble
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel.Agreement hiding project
open Uniform.Fields.SeedScanner
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open MinimumFold.Pack (Expressible)
open MinimumFold.Pack.ContextCode
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130
open TreeScan.Travel (size cat catNil)
open CompileTerm.Checked.Cursor (post state subState preNil atTail atHead splitPost atEnd)
variable {i t : Term n}
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {e p q r u v : Term n}
open TreeScan.Travel (fst snd pair)
open MinimumFold.Pack (bind)
open PathFold.Packed
open Loop (X I)
open TreeScan.Travel.Inputs
open TreeScan.Travel (Law catCons)
open Scan.MP
open Stopping
open Uniform.Fields.SeedScanner.Quote (Link)
open SourceProgram.Checked.AllowanceRead (target)
open Safe (apply3)


namespace Descent
open TupleCode (first rest)
open Script.Scan (nonzeroTerm liveEq)
open Traversal (Rules choose)
attribute [local irreducible] Arithmetic.Certificate.program
variable {x y z a b d k s l h j w : Term n}



open Descend (widthAt flag localCtx pos opp deny)
open TreeScan (present)
variable {P : Program 2} {atom binder : Term 3}

open Script.Scan (needLive passLive)
open ArityProgram (formulaArity)
open Descend (arg nextNeg nextConj nextEx)
open Sequence (headEq restEq)

open OpenCode (Part)
open TreeScan (memTransport presentHead presentTail)
open NumberLift (canonical pairCtx renameCtx)
variable {g : Term n}

open Lowering
open Opening (C R good)
open TreeScan (clashCell cutCell unaryCell terminal deniedCtx)
open TreeSyntax (ok)
open Evaluation (raw)
variable {S : Opening.Supports .number P NumberLift.check}

open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open Transfer Aux Aux.Replay
open Verify.Grammar (fixedLit)
open AddressCode (pack quoted)
open TreeSyntax (binary quote labelOk packOk cellOk)


namespace Width
open ObjectWalk.DiagonalRead (accepts widthTest)

def Atomic (atom : Term 3) :=
  ∀ {n : Nat} {Δ : List (Formula n)} {s : Term n} (z : Term n),
    Proof Δ (data s) → Proof Δ (tag s 0) →
    Proof Δ (valid z s (atom.subst (Scan.inputs s .zero .zero)))

def Binder (binder : Term 3) :=
  ∀ {n : Nat} {Δ : List (Formula n)} {s v : Term n} (z : Term n),
    Proof Δ (data s) → Proof Δ (tag s 3) →
    Proof Δ (valid z (Descend.nextEx s) v) →
    Proof Δ (valid z s (binder.subst (Scan.inputs s v .zero)))

theorem validSub (z s v : Term n) (σ : Fin n → Term m) :
    (valid z s v).subst σ = valid (z.subst σ) (s.subst σ) (v.subst σ) := by
  simp only [valid,WidthScan.valid,WidthScan.run,WidthScan.key,WidthScan.reserve,TreeScan.Travel.pair,TreeScan.Travel.plus,
    sizeAt,Descend.widthAt,TupleCode.first,rest,Evaluation.lower,Evaluation.raw,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero]

def template := valid (.var (n := 3) 0) (.var 1) (.var 2)
def machine (atom binder : Term 3) : Driver :=
  {driver (.zero 2) atom binder with result := Test.code template}

def give (atom binder : Term 3) (h : Proof Δ (valid z s v)) :
    Proof Δ ((machine atom binder).valid z s v) := by
  apply (Test.correct (Scan.inputs z s v) (A := template) (.eq _ _)).give
  rw [template,validSub]
  exact h
def take (h : Proof Δ ((machine atom binder).valid z s v)) : Proof Δ (valid z s v) := by
  have e := (Test.correct (Scan.inputs z s v) (A := template) (.eq _ _)).take h
  rw [template,validSub] at e
  exact e

def protocol (A : Atomic atom) (B : Binder binder) :
    (machine atom binder).Protocol where
  positive := Driver.positive _
  leaf := by
    intro n Δ z s h e
    have t := sole (P := .zero 2) (recover (P := .zero 2) (atom := atom) (binder := binder) h) e
    exact Driver.validMap (D := machine atom binder) (.refl _) (merge (.zero 2) atom binder t .zero .zero)
      (give atom binder (A z (recover (P := .zero 2) (atom := atom) (binder := binder) h) t))
  enter := enter (P := .zero 2) (atom := atom) (binder := binder) Descent.next
  unary := by
    intro n Δ z s v h e g y
    refine branch (recover (P := .zero 2) (atom := atom) (binder := binder) h) ?_
    intro j bound t
    have q := deg (.zero 2) atom binder t
    have l := leftChild (.zero 2) atom binder t
    have m := merge (.zero 2) atom binder t v .zero
    have ok := PRA.under (tag s j) (recover (P := .zero 2) (atom := atom) (binder := binder) h)
    have a := take (atom := atom) (binder := binder) (Driver.validMap (D := machine atom binder) l.symmEq (.refl _) (PRA.under _ y))
    match j with
    | 0 => exact .absurd ((PRA.under _ e).impElim q)
    | 1 => exact Driver.validMap (D := machine atom binder) (.refl _) m (give atom binder (linkNeg ok t a))
    | 2 =>
      have f := ((mapOne .pred q).eqTrans (predSucc _)).symmEq.eqTrans (PRA.under _ g)
      exact .absurd (.impElim (.succNotZero _) f)
    | 3 => exact Driver.validMap (D := machine atom binder) (.refl _) m (give atom binder (B z ok t a))
    | _+4 => omega
  other := by
    intro n Δ z s h e g
    have t := forked (P := .zero 2) (recover (P := .zero 2) (atom := atom) (binder := binder) h) e g
    exact Driver.activeMap (D := machine atom binder) (rightChild (.zero 2) atom binder s)
      (allow atom binder (.zero 2) _ (Descent.next.conj (recover (P := .zero 2) (atom := atom) (binder := binder) h) t).conjRight)
  binary := by
    intro n Δ z s v w h e g x y
    have t := forked (P := .zero 2) (recover (P := .zero 2) (atom := atom) (binder := binder) h) e g
    have a := take (atom := atom) (binder := binder) (Driver.validMap (D := machine atom binder) (leftChild (.zero 2) atom binder t).symmEq (.refl _) x)
    have b := take (atom := atom) (binder := binder) (Driver.validMap (D := machine atom binder) (rightChild (.zero 2) atom binder s).symmEq (.refl _) y)
    exact Driver.validMap (D := machine atom binder) (.refl _) (merge (.zero 2) atom binder t v w)
      (give atom binder (linkPair (recover (P := .zero 2) (atom := atom) (binder := binder) h) t a b))


def body (A : Atomic atom) (B : Binder binder)
    (h : Proof Γ (Uniform.admissible (.var 0) (.var 1))) :
    Proof Γ (WidthScan.valid (Evaluation.lower (Descend.transfer atom binder))
      (.binary .add Uniform.width Uniform.width)) := by
  let seed := Descend.seed
  have a := allow atom binder (.zero 2) Uniform.width (Seed.seedData h)
  have q := Driver.execute (protocol A B) a
  have e := headEq (Δ := Γ) (.refl (cons (.var (n := 2) 1)
    (cons .zero (cons (.var 0) OpenCode.context))))
  have r := take (atom := atom) (binder := binder) (Driver.validMap (D := machine atom binder) (.refl _)
    (mapTwo (machine atom binder).f.execute e.symmEq (.refl seed)) q)
  exact child r

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PhysicalLaunch.NumberSite
def runs (k : Nat) (A : Atomic atom) (B : Binder binder)
    (ok : Proof hypotheses (TreeSyntax.ok (Descend.transfer atom binder))) :
    MinimumFold.Pack.Physical.Setup.Runs (DynamicSite.Callback.production (DynamicSite.Callback.Concrete.chosen k))
      k (TreeSyntax.guard (Descend.transfer atom binder)) :=
  Opening.Width.runs k ok (body A B (.logical (.premise .zero)))

end Width
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
