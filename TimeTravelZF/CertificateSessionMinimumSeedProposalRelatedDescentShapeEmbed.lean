import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentShapeFixed
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenNumber
import TimeTravelZF.CertificateSessionMinimumSeedProposalStockAccess
import TimeTravelZF.CertificateSessionMinimumSeedScannerEither
import TimeTravelZF.CertificateSessionMinimumSeedSwitchLoop
import TimeTravelZF.CertificateSessionMinimumSeedScannerGenerator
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

open Inaccessible.Induction Aux Aux.Replay
open TreeScan.Library.Encode (val ident)
open Source.Quote (form num lit)
open TreeScan.Rename (extend)
namespace Shape

open TreeScan.Rename (shapeTerm twoSlots renderAtom)
open ZF.Bisimulation (templates same_scoped belongs_scoped)
open Aux.F

theorem underMap (v : Nat → Term n) (σ : Nat → Nat) :
    extend v ∘ ZF.up σ = extend (v ∘ σ) := by
  funext i
  cases i <;> rfl

theorem rename (A : F) (σ : Nat → Nat) (v : Nat → Term n) (η : Nat → Num → Term n) (d : Nat) :
    code v η d (A.rename σ) = code (v ∘ σ) η d A := by
  induction A generalizing v σ d <;> simp only [F.rename,code,Function.comp_apply, *,underMap]

theorem embedEq (A : ZF.Formula) (v : Nat → Term n) (η : Nat → Num → Term n) (d : Nat) :
    code v η d (embed A) = shapeTerm 6 v A := by
  induction A generalizing v <;> simp only [F.embed,code,shapeTerm, *] <;> rfl

theorem congruent (off : Nat) (A : ZF.Formula) {m : Nat} (sc : A.Scoped m) (v u : Nat → Term n)
    (h : ∀ i, i < m → v i = u i) : shapeTerm off v A = shapeTerm off u A := by
  induction A generalizing v u m with
  | eq i j =>
    have w := (ZF.Formula.scoped_eq _ _ _).mp sc
    rw [shapeTerm,shapeTerm,h i w.1,h j w.2]
  | mem i j =>
    have w := (ZF.Formula.scoped_mem _ _ _).mp sc
    rw [shapeTerm,shapeTerm,h i w.1,h j w.2]
  | neg a ih =>
    rw [shapeTerm,shapeTerm,ih ((ZF.Formula.scoped_neg _ _).mp sc) v u h]
  | conj a b l r =>
    have w := (ZF.Formula.scoped_conj _ _ _).mp sc
    rw [shapeTerm,shapeTerm,l w.1 v u h,r w.2 v u h]
  | ex a ih =>
    rw [shapeTerm,shapeTerm,ih ((ZF.Formula.scoped_ex _ _).mp sc) (extend v) (extend u) ?_]
    intro i lt
    cases i with
    | zero => rfl
    | succ j => exact congrArg (Term.unary .succ) (h j (Nat.lt_of_succ_lt_succ lt))

theorem atomEq (A : ZF.Formula) (sc : A.Scoped 2) (i j : Nat) (v : Nat → Term n) (η : Nat → Num → Term n) (d : Nat) :
    code v η d (embed (ZF.ObjectTranslation.atom A i j)) = shapeTerm 6 (twoSlots (v i) (v j)) A := by
  rw [ZF.ObjectTranslation.atom,← embed_rename,rename,embedEq]
  apply congruent _ _ sc
  intro k lt
  match k with
  | 0 | 1 => rfl
  | _+2 => omega

def rendered (A : ZF.Formula) (v : Nat → Term n) (η : Nat → Num → Term n) (d : Nat) :
    Proof Δ (.eq (TreeScan.rendered (shapeTerm 0 v A)) (code v η d (embed (templates.translate A)))) := by
  match A with
  | .eq i j =>
    rw [ZF.ObjectTranslation.translate,atomEq _ templates.eqScope]
    exact renderAtom 0 (by decide) _ _
  | .mem i j =>
    rw [ZF.ObjectTranslation.translate,atomEq _ templates.memScope]
    exact renderAtom 1 (by decide) _ _
  | .neg a => exact (renderNeg _).eqTrans (Elevate.tagMap 8 (rendered a v η d))
  | .conj a b => exact (renderJoin _ _).eqTrans (Elevate.joinMap 9 (rendered a v η d) (rendered b v η d))
  | .ex a => exact (renderExists _).eqTrans (Elevate.tagMap 10 (rendered a (extend v) η d))
termination_by structural A

def least (i : Nat) (v : Nat → Term n) (η : Nat → Num → Term n) (d : Nat) :
    Proof Δ (.eq (.unary AuxCode.least (v i)) (code v η d (Aux.Rows.leastInductive i))) := by
  have h := rendered (Δ := Δ) (ZF.Omega.leastInductive 0) (fun _ => v i) η d
  rw [Aux.Rows.translateLeast] at h
  have m := rename (Aux.Rows.leastInductive 0) (fun _ => i) v η d
  rw [Aux.Rows.renameLeast] at m
  rw [m]
  let σ : Fin 1 → Term n := Fin.cases (v i) Fin.elim0
  exact (unaryComp (Source.render templates) EmbeddedCode.leastZF σ (.refl _)).eqTrans
    ((renderMap (Quote.Embed.Least.unfoldAt _)).eqTrans h)

def belongs (i j : Nat) (v : Nat → Term n) (η : Nat → Num → Term n) (d : Nat) :
    Proof Δ (.eq (member (v i) (v j)) (code v η d (belongsAt i j))) :=
  rendered (.mem i j) v η d
end Shape
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer