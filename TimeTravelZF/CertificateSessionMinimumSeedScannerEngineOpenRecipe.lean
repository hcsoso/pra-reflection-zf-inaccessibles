import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineOpenCells
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentBinderWidthCells
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsAvailable
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookStaticQuote
import TimeTravelZF.TripAgreementWidthBooks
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

open Opening.Specialize (applyTree)
open Transfer.Index (Idx entry)
open Shape (Arg)
open TreeScan.Clauses (Covers)
variable {σ ρ : Nat → Term n}

def Bounded (Δ : List (Formula n)) (d : Term n) : List (Arg n) → Type
  | [] => Unit
  | .number _ :: xs => Bounded Δ d xs
  | .object t :: xs => Proof Δ (Internal.lower d (.unary .succ t)) × Bounded Δ d xs

def pushCover (c : Covers Δ d m σ) (h : Proof Δ (Internal.lower d (.unary .succ t))) :
    Covers Δ d (m+1) (ZF.push t σ) := by
  intro i hi
  cases i with
  | zero => exact h
  | succ i => exact c i (Nat.lt_of_succ_lt_succ hi)

def scope {m : Nat} {σ : Nat → Term n} {d : Term n} (A : F) (η : Nat → Num → Term n) (j : Nat) (fit : A.obj ≤ m) (c : Covers Δ d m σ) :
    Proof Δ (ObjectRoom.valid d (Shape.code σ η j A)) := by
  match A with
  | .eq i k =>
    exact ObjectRoom.pairAt (ObjectRoom.pair0 (σ i) (σ k))
      (c i (Nat.le_trans (Nat.le_max_left _ _) fit)) (c k (Nat.le_trans (Nat.le_max_right _ _) fit))
  | .mem i k =>
    exact ObjectRoom.pairAt (ObjectRoom.pair1 (σ i) (σ k))
      (c i (Nat.le_trans (Nat.le_max_left _ _) fit)) (c k (Nat.le_trans (Nat.le_max_right _ _) fit))
  | .prec i k =>
    exact ObjectRoom.pairAt (ObjectRoom.pair2 (σ i) (σ k))
      (c i (Nat.le_trans (Nat.le_max_left _ _) fit)) (c k (Nat.le_trans (Nat.le_max_right _ _) fit))
  | .roof i => exact Bounds.transport (ObjectRoom.one3 (σ i)).symmEq (ObjectRoom.locate (c i fit))
  | .bank i => exact Bounds.transport (ObjectRoom.one4 (σ i)).symmEq (ObjectRoom.locate (c i fit))
  | .row u i => exact Bounds.transport (ObjectRoom.row (η j u) (σ i)).symmEq (ObjectRoom.locate (c i fit))
  | .numEq a b => exact ObjectRoom.atom (ObjectRoom.atom6 (.binary .pairCode (η j a) (η j b))) _
  | .lt a b => exact ObjectRoom.atom (ObjectRoom.atom7 (.binary .pairCode (η j a) (η j b))) _
  | .neg a => exact Bounds.transport (ObjectRoom.neg _).symmEq (scope a η j fit c)
  | .conj a b =>
    exact ObjectRoom.joinValid
      (scope a η j (Nat.le_trans (Nat.le_max_left _ _) fit) c)
      (scope b η j (Nat.le_trans (Nat.le_max_right _ _) fit) c)
  | .ex a => exact ObjectRoom.bind (scope a η j (Nat.sub_le_iff_le_add.mp fit) c.more)
  | .exN a => exact Bounds.transport (ObjectRoom.num _).symmEq (scope a η (j+1) fit c)
termination_by structural A

def shapeFit (A : F) (fit : A.obj ≤ m) (c : Covers Δ d m σ) (h : Shape.Regular Δ ρ) :
    Proof Δ (fits d (Shape.code σ (Shape.realize ρ) 0 A)) :=
  formula (Shape.fixed _ _ _ _ (Shape.regular h)) (scope A _ _ fit c)

def applyNumber (a t b g : Term n) (fa : Proof Δ (fits d (tagTerm 11 a))) (fb : Proof Δ (fits d b))
    (child : Proof Δ (wide d l)) :
    Proof Δ (wide d (applyTree 9 a (Consistency.num t) b g l)) := by
  let key := tagTerm 11 a
  let bg := cons b g
  let ctx := cons (deny key) bg
  let r := clashTree b (cons (deny b) bg)
  exact cut fa (keep (cons key g) (cons key bg) child)
    (number a t b ctx _ fb (keepCtx _ _ r)
      (keep (cons (deny b) bg) (cons (deny b) ctx) (clash _ _ _))) bg

def applyObject (a t b g : Term n) (lt : Proof Δ (Internal.lower d (.unary .succ t)))
    (fa : Proof Δ (fits d (tagTerm 10 a))) (fb : Proof Δ (fits d b))
    (child : Proof Δ (wide d l)) :
    Proof Δ (wide d (applyTree 7 a (.unary SourceProgram.literal t) b g l)) := by
  let key := tagTerm 10 a
  let bg := cons b g
  let ctx := cons (deny key) bg
  let r := clashTree b (cons (deny b) bg)
  exact cut fa (keep (cons key g) (cons key bg) child)
    (object a t b ctx _ lt fb (keepCtx _ _ r)
      (keep (cons (deny b) bg) (cons (deny b) ctx) (clash _ _ _))) bg

def chain {m : Nat} {σ ρ : Nat → Term n} {l : Term n} (A : F) (g : Term n) (xs : List (Arg n)) (ok : Shape.allowed Δ xs)
    (bd : Bounded Δ d xs) (fit : (Shape.wrap A xs).obj ≤ m) (c : Covers Δ d m σ)
    (h : Shape.Regular Δ ρ) (child : Proof Δ (wide d l)) :
    Proof Δ (wide d (Shape.chain A g σ ρ l xs)) := by
  match xs with
  | [] => exact child
  | .number t :: xs =>
    have next := Shape.addReg h ok.1
    exact chain A g xs ok.2 bd fit c next (applyNumber _ t _ g
      (shapeFit (.exN (Shape.wrap A xs)) fit c h) (shapeFit (Shape.wrap A xs) fit c next) child)
  | .object t :: xs =>
    have next := pushCover c bd.1
    have eq : (Shape.wrap A xs).obj ≤ m+1 := Nat.sub_le_iff_le_add.mp fit
    exact chain A g xs ok bd.2 eq next h (applyObject _ t _ g bd.1
      (shapeFit (.ex (Shape.wrap A xs)) fit c h) (shapeFit (Shape.wrap A xs) eq next h) child)
termination_by structural xs

def book (B : Book) (d : Term n) : Proof Δ (wide d (addr B)) :=
  WidthScan.change (Static.lowerAt B).symmEq (.refl _) (WidthScan.Compiler.closedBook B.closed B.fits d)

def build (B : Book) (A : F) (g : Term n) (xs : List (Arg n)) (e : B.bad = Shape.wrap A xs)
    (ok : Shape.allowed Δ xs) (bd : Bounded Δ d xs) :
    Proof Δ (wide d (Terms.build B A g xs)) := by
  have fit := B.fits.1
  rw [e] at fit
  exact chain A g xs ok bd fit (fun i hi => False.elim (Nat.not_lt_zero i hi)) Shape.reg
    (keep _ _ (book B d))

def recipe (j : Idx) (A : F) (g : Term n) (xs : List (Arg n)) (e : (entry j).bad = Shape.wrap A xs)
    (ok : Shape.allowed Δ xs) (bd : Bounded Δ d xs) :
    Proof Δ (wide d (Shape.recipe j A g xs)) :=
  build (entry j) A g xs e ok bd

end Width
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
