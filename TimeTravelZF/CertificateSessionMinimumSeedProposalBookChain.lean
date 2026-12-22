import TimeTravelZF.CertificateSessionMinimumSeedProposalBookOpen
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentCells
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


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PhysicalLaunch
open TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation renaming Scheme → NumericScheme
open Lowering
open Script.Scan
namespace Opening

namespace Specialize
open AddressCode (quoted)
open NumberLift (fixed canonical)
attribute [local irreducible] Arithmetic.Certificate.program
variable {a b g u t z l r w : Term n} {P : Program 2} {R₀ : NumericScheme}

open TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent (proofAt cutTree keepTree)
open Descend (deny)
open Inaccessible.Induction.Transfer.Index (Idx entry)
variable {v : Term n}

def singleton (a g : Term n) :
    Proof Δ (Travel.sub (C (cons a .zero)) (C (cons a g))) :=
  (mapTwo Lists.included ((Opening.push a .zero).eqTrans
    (mapTwo .nodeCode (.refl _) Elevate.nil)) (Opening.push a g)).eqTrans
    (Travel.subCons (Travel.memHead _ _) (Travel.subNil _))

def skip (a b g : Term n) :
    Proof Δ (Travel.sub (C (cons a g)) (C (cons a (cons b g)))) := by
  have h : Proof Δ (Travel.sub (C g) (C g)) :=
    (Travel.diagonalLaw.prove Travel.diagonalRules (C g) .zero .zero).conjLeft
  exact (mapTwo Lists.included (Opening.push a g) ((Opening.push a _).eqTrans
    (mapTwo .nodeCode (.refl _) (Opening.push b g)))).eqTrans
    (Travel.subCons (Travel.memHead _ _) (Travel.weaken _ (Travel.weaken _ h)))

def beginBook (j : Idx) (g : Term n) :=
  let B := entry j
  let a := Term.numeral (n := n) (Aux.Replay.Numeric.formulaCode B.bad)
  keepTree (cons a .zero) (cons a g) (Descent.addr B)

variable (S : Supports .number P NumberLift.check) (T : Support P R₀)

include S in
def start (books : Descent.Books P) (j : Idx) (z g : Term n) :
    Proof Δ (proofAt P z (cons (.numeral (Aux.Replay.Numeric.formulaCode (entry j).bad)) g) (beginBook j g)) :=
  Descent.keep S (singleton _ _) (books z j)

def useTree (j : Nat) (a w b g l r : Term n) :=
  let key := tagTerm (if j = 7 then 10 else 11) a
  let ctx := cons (deny key) g
  cutTree key g l (openAt j a w ctx (keepTree (cons (deny b) g) (cons (deny b) ctx) r))

include S T in
def takeObject (t : Term n) (cg : Proof Δ (canonical g))
    (ha : Proof Δ (fixed a)) (fb : Proof Δ (fixed b))
    (e : Proof Δ (.eq (TreeScan.Inst.result a t) b))
    (book : Proof Δ (proofAt P z (cons (tagTerm 10 a) g) l))
    (child : Proof Δ (proofAt P z (cons (deny b) g) r)) :
    Proof Δ (proofAt P z g (useTree 7 a (.unary SourceProgram.literal t) b g l r)) := by
  let d := deny (tagTerm 10 a)
  have ctx := NumberLift.pairCtx (NumberLift.neg (NumberLift.obj ha)) cg
  have right := Descent.keep S (skip (deny b) d g) child
  exact Descent.cut S book (object T t ctx ha (presentHead _ _) (NumberLift.rewrite e fb)
    (Descent.proofMap (mapTwo .nodeCode (Elevate.tagMap 8 e) (.refl _)) (.refl _) right))

include S T in
def takeNumber (cg : Proof Δ (canonical g)) (ht : Proof Δ (NumberLift.term t))
    (ha : Proof Δ (fixed a)) (fb : Proof Δ (fixed b))
    (e : Proof Δ (.eq (R₀.form a .zero t) b))
    (book : Proof Δ (proofAt P z (cons (tagTerm 11 a) g) l))
    (child : Proof Δ (proofAt P z (cons (deny b) g) r)) :
    Proof Δ (proofAt P z g (useTree 9 a (Consistency.num t) b g l r)) := by
  let d := deny (tagTerm 11 a)
  have ctx := NumberLift.pairCtx (NumberLift.neg (NumberLift.bind ha)) cg
  have right := Descent.keep S (skip (deny b) d g) child
  exact Descent.cut S book (number T ctx ha ht (presentHead _ _) (NumberLift.rewrite e fb)
    (Descent.proofMap (mapTwo .nodeCode (Elevate.tagMap 8 e) (.refl _)) (.refl _) right))

def applyTree (j : Nat) (a w b g l : Term n) :=
  let key := tagTerm (if j = 7 then 10 else 11) a
  let bg := cons b g
  useTree j a w b bg (keepTree (cons key g) (cons key bg) l)
    (Descent.clashTree b (cons (deny b) bg))

include S in
def closeAt (z b g : Term n) :
    Proof Δ (proofAt P z (cons (deny b) (cons b g))
      (Descent.clashTree b (cons (deny b) (cons b g)))) := by
  have h := (Opening.push (Δ := Δ) (deny b) (cons b g)).eqTrans
    (mapTwo .nodeCode (Descent.denyEq b) (Opening.push b g))
  exact Descent.clash S (memTransport h (.refl _) (presentTail _ (presentHead _ _)))
    (memTransport h (.refl _) (presentHead _ _))
include S T in
def objectStep (t : Term n) (cg : Proof Δ (canonical g))
    (ha : Proof Δ (fixed a)) (fb : Proof Δ (fixed b))
    (e : Proof Δ (.eq (TreeScan.Inst.result a t) b))
    (book : Proof Δ (proofAt P z (cons (tagTerm 10 a) g) l)) :
    Proof Δ (proofAt P z (cons b g) (applyTree 7 a (.unary SourceProgram.literal t) b g l)) :=
  takeObject S T t (NumberLift.pairCtx fb cg) ha fb e
    (Descent.keep S (skip _ _ _) book) (closeAt S _ _ _)

include S T in
def numberStep (cg : Proof Δ (canonical g)) (ht : Proof Δ (NumberLift.term t))
    (ha : Proof Δ (fixed a)) (fb : Proof Δ (fixed b))
    (e : Proof Δ (.eq (R₀.form a .zero t) b))
    (book : Proof Δ (proofAt P z (cons (tagTerm 11 a) g) l)) :
    Proof Δ (proofAt P z (cons b g) (applyTree 9 a (Consistency.num t) b g l)) :=
  takeNumber S T (NumberLift.pairCtx fb cg) ht ha fb e
    (Descent.keep S (skip _ _ _) book) (closeAt S _ _ _)

end Specialize
end Opening
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
