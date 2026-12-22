import TimeTravelZF.CertificateSessionMinimumSeedProposalBookChoose
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsFixed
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

def twiceCtx (g : Term n) := liftO (liftO g)
def addWitness (a g : Term n) := cons a (liftO g)

def twoRead (a g l : Term n) :=
  keepTree (cons (ex (ex a)) g) g (singleTree (ex a) g (singleTree a (liftO g) l))

include S in
def readProof (cg : Proof Δ (canonical g)) (fa : Proof Δ (fixed a))
    (mem : Proof Δ (present g (ex (ex a))))
    (child : Proof Δ (proofAt P z (cons a (twiceCtx g)) l)) :
    Proof Δ (proofAt P z g (twoRead a g l)) :=
  keep S (add (ofRaw cg (NumberLift.obj (NumberLift.obj fa)) mem) (same g))
    (single S cg (NumberLift.obj fa) (single S ((Object.liftCtx _).impElim cg) fa child))

def temp (a x g : Term n) := cons (deny (ex a)) (cons (rep x .zero) (liftO g))
def placed (a x y g : Term n) :=
  cons (deny a) (cons (rep y .zero) (liftO (temp a x g)))
def inputs (a x y g : Term n) :=
  cons (deny a) (cons (rep x .one) (cons (rep y .zero) (twiceCtx g)))
def twoGive (a x y g l : Term n) :=
  chooseTree x (ex a) g (chooseTree y a (temp a x g)
    (keepTree (inputs a x y g) (placed a x y g) l))

def seatSub (a y g : Term n) (hx : Proof Δ (NumberLift.term x)) :
    Proof Δ (Travel.sub (C (inputs a x y g)) (C (placed a x y g))) := by
  have e := (liftCons (Δ := Δ) (deny (ex a)) (cons (rep x .zero) (liftO g))).eqTrans
    (mapTwo .nodeCode (.refl _) ((liftCons _ _).eqTrans
      (mapTwo .nodeCode (Terms.liftRep hx .zero) (.refl _))))
  refine (mapTwo Lists.included (.refl _) (Opening.Cmap (mapTwo .nodeCode (.refl (deny a))
    (mapTwo .nodeCode (.refl (rep y .zero)) e)))).eqTrans ?_
  unfold inputs twiceCtx
  shelf_sub

include S T B in
def giveProof (cg : Proof Δ (canonical g)) (fa : Proof Δ (fixed a))
    (hx : Proof Δ (NumberLift.term x)) (hy : Proof Δ (NumberLift.term y))
    (mem : Proof Δ (present g (deny (ex (ex a)))))
    (child : Proof Δ (proofAt P z (inputs a x y g) l)) :
    Proof Δ (proofAt P z g (twoGive a x y g l)) :=
  choose S T B cg hx (NumberLift.obj fa) mem
    (choose S T B (pairCtx (NumberLift.neg (NumberLift.obj fa))
      (pairCtx (repFixed hx .zero) ((Object.liftCtx _).impElim cg)))
        hy fa (presentHead _ _) (keep S (seatSub _ _ _ hx) child))

def liftNum (q : Aux.Rows.Test) (x y : Term n) :
    Proof Δ (.eq (raised (number q x y)) (number q x y)) := by
  cases q with
  | equality => exact (rising _).eqTrans (Elevate.run6 _ _ _)
  | membership => exact (rising _).eqTrans (Elevate.run7 _ _ _)
def carry (rev : Bool) (q : Aux.Rows.Test) (x y : Term n)
    (m : Proof Δ (present g (side rev (number q x y)))) :
    Proof Δ (present (liftO g) (side rev (number q x y))) := by
  refine memTransport (.refl _) (Proof.symmEq ?_) (Inert.memO m)
  cases rev with
  | false => exact liftNum _ _ _
  | true => exact (raisedNeg _).eqTrans (Elevate.tagMap 8 (liftNum _ _ _))

end Shell
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
