import TimeTravelZF.CertificateSessionMinimumSeedProposalBookAtomSub
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsMachine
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


namespace Shell
open Shape.Compare.Local (has)
open Shape.Compare
variable {c : Term n}


open TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation (concrete)
open Opening.Specialize (Support)
open NumberLift (fixed term)
open Terms (rep repFixed)
open Shape.Compare (number relation)
open Local (tail head pick)
variable (S : Opening.Supports .number P NumberLift.check) (T : Support P concrete) (B : Books P)


open AddressCode (liftO)


open Terms (Machine Cases graph)
open BodyInduction (twice)
variable {M : Machine} (D : Cases P M)


open Translation (split)
open Elevate (joinMap tagMap)
open BodyInduction (atomP appTag appPair)

open ArityProgram (atomArity)
def testTag (s : Term n) := TupleCode.first (arg s)
def leftArg (s : Term n) := fst (TupleCode.rest (arg s))
def rightArg (s : Term n) := snd (TupleCode.rest (arg s))

def alive (h : Proof Δ (data s)) (t : Proof Δ (tag s 0)) :
    Proof Δ (nonzeroTerm (.unary atomArity (arg s))) :=
  liveEq ((mapOne formulaArity (shapeAt h t)).eqTrans (Bounds.atomicArity _))
    (needLive (Bounds.initial h.conjLeft))

def classify (h : Proof Δ (data s)) (t : Proof Δ (tag s 0)) :
    Proof Δ (.eq (arg s) (split (testTag s) (leftArg s) (rightArg s))) := by
  have nz : Proof Δ (nonzeroTerm (arg s)) :=
    .impIntro (.impElim (PRA.under _ (alive h t)) ((mapOne atomArity assumeEq).eqTrans
      (Bounds.nullEq Bounds.atomRows)))
  have p := (PairRange.nonempty nz).symmEq
  exact p.eqTrans (mapTwo .nodeCode (Sequence.headEq p).symmEq
    ((Sequence.restEq p).symmEq.eqTrans (PairRange.allPairs _).symmEq))

def tagOne (h : Proof Δ (data s)) (t : Proof Δ (tag s 0)) (e : Proof Δ (nonzeroTerm (testTag s))) :
    Proof Δ (.eq (testTag s) .one) := by
  let i := Term.unary .pred (testTag s)
  have u := (zeroCases _).impElim e
  refine Orient.split (.eq i .zero) ((PRA.under _ u).eqTrans (mapOne .succ assumeEq)) ?_
  have v : Proof (nonzeroTerm i :: Δ) (nonzeroTerm i) := .logical (.premise .zero)
  have w := (PRA.under _ u).eqTrans (mapOne .succ ((zeroCases _).impElim v))
  have p := (PRA.under _ (classify h t)).eqTrans (mapTwo .nodeCode w (.refl _))
  exact .absurd ((PRA.under _ (alive h t)).impElim ((mapOne atomArity p).eqTrans
    (Bounds.overflow Bounds.atomRows _ _)))

def parsed (q : Aux.Rows.Test) (h : Proof Δ (data s)) (t : Proof Δ (tag s 0))
    (e : Proof Δ (.eq (testTag s) (.numeral (index q)))) :
    Proof Δ (.eq (TupleCode.first s) (syntaxAt q (leftArg s) (rightArg s))) :=
  (shapeAt h t).eqTrans (mapTwo .nodeCode (.refl _)
    ((classify h t).eqTrans (mapTwo .nodeCode e (.refl _))))

def terms (q : Aux.Rows.Test) (h : Proof Δ (data s))
    (e : Proof Δ (.eq (TupleCode.first s) (syntaxAt q x y))) :
    Proof Δ (.conj (Bounds.inTerm (widthAt s) x) (Bounds.inTerm (widthAt s) y)) := by
  have a := (mapOne formulaArity e).eqTrans (Bounds.atomicArity _)
  cases q with
  | equality => exact Bounds.splitAt (a.eqTrans (Bounds.sameArity x y)) (Bounds.initial h.conjLeft)
  | membership => exact Bounds.splitAt (a.eqTrans (Bounds.lessArity x y)) (Bounds.initial h.conjLeft)

def branch (M : Machine) (q : Aux.Rows.Test) (s : Term n) :=
  Traversal.choose (flag s)
    (atomTree M false q (widthAt s) (leftArg s) (rightArg s) (localCtx s))
    (atomTree M true q (widthAt s) (leftArg s) (rightArg s) (localCtx s))
def dispatch (M : Machine) (s : Term n) :=
  Traversal.choose (testTag s) (branch M .equality s) (branch M .membership s)

include S T B D in
def orient (q : Aux.Rows.Test) (z : Term n) (h : Proof Δ (data s))
    (e : Proof Δ (.eq (TupleCode.first s) (syntaxAt q (leftArg s) (rightArg s)))) :
    Proof Δ (valid P z s (branch M q s)) := by
  have l := (mapTwo AuxCode.matrix (.refl (widthAt s)) e).eqTrans (objectEq q _ _ _)
  have r := (mapTwo AuxCode.signed e (.refl .zero)).eqTrans (signedEq q _ _)
  have a := terms q h e
  refine Orient.split (.eq (flag s) .zero) ?_ ?_
  · let F := Formula.eq (flag s) .zero
    have f : Proof (F :: Δ) F := .logical (.premise .zero)
    have g := liveEq (Driver.chooseZero f .one .zero).symmEq (.succNotZero _)
    have p := PRA.under F h
    have yes := (atZero f (widthAt s) _).eqTrans (PRA.under F l)
    have no := (atLive g (widthAt s) _).eqTrans (PRA.under F r)
    have pos := memTransport (.refl _) yes.symmEq p.conjRight.conjRight.conjLeft
    have neg := memTransport (.refl _) (tagMap 8 no.symmEq) p.conjRight.conjRight.conjRight
    have c := p.conjRight.conjLeft
    exact proofMap (.refl _) (Driver.chooseZero f _ _)
      (atomProof S T B D false q z c.conjLeft c.conjRight.conjRight
        (PRA.under F a.conjLeft) (PRA.under F a.conjRight) pos neg)
  · let F := nonzeroTerm (flag s)
    have f : Proof (F :: Δ) F := .logical (.premise .zero)
    have g := Driver.chooseLive f .one .zero
    have p := PRA.under F h
    have yes := (atLive f (widthAt s) _).eqTrans (PRA.under F r)
    have no := (atZero g (widthAt s) _).eqTrans (PRA.under F l)
    have pos := memTransport (.refl _) yes.symmEq p.conjRight.conjRight.conjLeft
    have neg := memTransport (.refl _) (tagMap 8 no.symmEq) p.conjRight.conjRight.conjRight
    have c := p.conjRight.conjLeft
    exact proofMap (.refl _) (Driver.chooseLive f _ _)
      (atomProof S T B D true q z c.conjLeft c.conjRight.conjRight
        (PRA.under F a.conjLeft) (PRA.under F a.conjRight) neg pos)

include S T B D in
def step (z : Term n) (h : Proof Δ (data s)) (t : Proof Δ (tag s 0)) :
    Proof Δ (valid P z s (dispatch M s)) := by
  refine Orient.split (.eq (testTag s) .zero) ?_ ?_
  · have e : Proof (.eq (testTag s) .zero :: Δ) (.eq (testTag s) .zero) := assumeEq
    have p := PRA.under (.eq (testTag s) .zero) h
    exact proofMap (.refl _) (Driver.chooseZero e _ _)
      (orient S T B D .equality z p (parsed .equality p (PRA.under _ t) e))
  · have e : Proof (nonzeroTerm (testTag s) :: Δ) (nonzeroTerm (testTag s)) := .logical (.premise .zero)
    have p := PRA.under (nonzeroTerm (testTag s)) h
    have q := PRA.under (nonzeroTerm (testTag s)) t
    exact proofMap (.refl _) (Driver.chooseLive e _ _)
      (orient S T B D .membership z p (parsed .membership p q (tagOne p q e)))

theorem dispatchSub (σ : Fin n → Term m) (s : Term n) :
    (dispatch M s).subst σ = dispatch M (s.subst σ) := by
  simp only [dispatch,branch,Traversal.choose,testTag,flag,leftArg,rightArg,localCtx,Descend.widthAt,
    arg,fst,snd,TupleCode.first,TupleCode.rest,treeSub,Term.subst_unary,Term.subst_ternary]

def program := dispatch Terms.machine (.var (n := 3) 0)
include S T in
def certified (L : Terms.Library P) : Atomic P Shell.program := by
  intro n Δ s z h t
  unfold Shell.program
  rw [dispatchSub]
  exact step S T L.books (Terms.casesFor S T L) z h t

end Shell
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
