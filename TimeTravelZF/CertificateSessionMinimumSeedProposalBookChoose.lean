import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTerminal
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookCancel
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
def ex (a : Term n) := tagTerm 10 a
def raised (a : Term n) := Term.unary LiftNumber.obj a
def rising (a : Term n) : Proof Δ (.eq (raised a) (Elevate.run a .zero)) :=
  ternaryComp RenameCode.rename _ _ _ (Fin.cases a Fin.elim0)
    (.equation (.proj 0 _)) (.equation (.zero _)) (constantAt 1 _)
def raisedNeg (a : Term n) : Proof Δ (.eq (raised (deny a)) (deny (raised a))) :=
  (rising _).eqTrans ((Elevate.run8 _ _).eqTrans (Elevate.tagMap 8 (rising _).symmEq))
def raisedEx (a : Term n) : Proof Δ (.eq (raised (ex a)) (ex (Elevate.run a .one))) :=
  (rising _).eqTrans (Elevate.run10 _ _)

def liftCons (a g : Term n) :
    Proof Δ (.eq (liftO (cons a g)) (cons (raised a) (liftO g))) := by
  exact (TreeScan.imageEq _ _).symmEq.eqTrans ((TreeScan.imageCons _ _ _).eqTrans
    (mapTwo .nodeCode (.refl _) (TreeScan.imageEq _ _)))

def singleTree (a g l : Term n) :=
  let h := cons (ex a) g
  AddressCode.witness a h (keepTree (cons a (liftO g)) (cons a (liftO h)) l)

include S in
def single (cg : Proof Δ (canonical g)) (fa : Proof Δ (fixed a))
    (child : Proof Δ (proofAt P z (cons a (liftO g)) l)) :
    Proof Δ (proofAt P z (cons (ex a) g) (singleTree a g l)) := by
  refine witness S (pairCtx (NumberLift.obj fa) cg) fa (presentHead _ _) (keep S ?_ child)
  exact (mapTwo Lists.included (.refl _) (Opening.Cmap
    (mapTwo .nodeCode (.refl _) (liftCons _ _)))).eqTrans (Opening.Specialize.skip _ _ _)

def zeroTree (a b g l : Term n) :=
  Opening.Specialize.openAt 7 (Elevate.run b .one) (.unary SourceProgram.literal .zero) (cons a (liftO g)) l

include T in
def zeroAt (cg : Proof Δ (canonical g)) (fa : Proof Δ (fixed a)) (fb : Proof Δ (fixed b))
    (mem : Proof Δ (present g (deny (ex b))))
    (child : Proof Δ (proofAt P z (cons (deny b) (cons a (liftO g))) l)) :
    Proof Δ (proofAt P z (cons a (liftO g)) (zeroTree a b g l)) := by
  have e := Restore.cancel fb
  have c := pairCtx fa ((Object.liftCtx _).impElim cg)
  have m := memTransport (.refl _) ((raisedNeg _).eqTrans (Elevate.tagMap 8 (raisedEx b))).symmEq
    (Inert.memO mem)
  exact Opening.Specialize.object T .zero c ((Object.global Object.formRules .one b).impElim fb)
    (presentTail _ m) (NumberLift.rewrite e fb)
    (proofMap (mapTwo .nodeCode (Elevate.tagMap 8 e) (.refl _)) (.refl _) child)

def supplyTree (t g : Term n) :=
  Shape.recipe ⟨4,by decide⟩ Shape.existenceA g [.number t]

include S T B in
def supply (z : Term n) (cg : Proof Δ (canonical g)) (ht : Proof Δ (NumberLift.term t)) :
    Proof Δ (proofAt P z (cons (deny (ex (rep t .zero))) g) (supplyTree t g)) := by
  let v := TreeScan.Rename.extend (Term.numeral : Nat → Term n)
  have e := repEq v (Shape.addReg Shape.reg ht) 0
  exact proofMap (mapTwo .nodeCode (Elevate.tagMap 8 (Elevate.tagMap 10 e.symmEq)) (.refl _)) (.refl _)
    (Shape.derive S T B ⟨4,by decide⟩ Shape.existenceA [.number t] rfl z cg ⟨ht,()⟩)

def chooseTree (t b g l : Term n) :=
  let a := rep t .zero
  cutTree (ex a) g (singleTree a g (zeroTree a b g l)) (supplyTree t g)

include S T B in
def choose (cg : Proof Δ (canonical g)) (ht : Proof Δ (NumberLift.term t))
    (fb : Proof Δ (fixed b)) (mem : Proof Δ (present g (deny (ex b))))
    (child : Proof Δ (proofAt P z (cons (deny b) (cons (rep t .zero) (liftO g))) l)) :
    Proof Δ (proofAt P z g (chooseTree t b g l)) :=
  cut S (single S cg (repFixed ht _) (zeroAt T cg (repFixed ht _) fb mem child))
    (supply S T B z cg ht)

end Shell
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
