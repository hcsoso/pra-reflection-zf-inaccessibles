import TimeTravelZF.CertificateSessionMinimumSeedProposalBookAtom
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsSub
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
def index : Aux.Rows.Test → Nat
  | .equality => 0
  | .membership => 1

def rawAtom (j : Nat) (x y : Term n) :=
  tagTerm 4 (tagTerm 4 (joinCode 3 (snd (.unary valuePair x))
    (joinCode 3 (fst (.unary valuePair y)) (joinCode j .one .zero))))
def rawEq (j : Nat) (x y : Term n) :
    Proof Δ (.eq (.unary atomP (split (.numeral j) x y)) (rawAtom j x y)) := by
  let ρ : Fin 1 → Term n := Fin.cases (split (.numeral j) x y) Fin.elim0
  have e : Proof Δ (.eq (.app pred ρ) (Travel.pair (.numeral j) (Travel.pair x y))) :=
    (mapOne .pred (nodeEq _ _)).eqTrans (predSucc _)
  have tag := (unaryComp .leftCode _ _ e).eqTrans (pairFields.left _ _)
  have p := (unaryComp .rightCode _ _ e).eqTrans (pairFields.right _ _)
  have el := (unaryComp .leftCode _ _ p).eqTrans (pairFields.left _ _)
  have er := (unaryComp .rightCode _ _ p).eqTrans (pairFields.right _ _)
  have l := unaryComp .rightCode _ _ (unaryComp valuePair _ _ el)
  have r := unaryComp .leftCode _ _ (unaryComp valuePair _ _ er)
  have test := binaryComp .nodeCode _ _ ρ tag (binaryComp .pairCode _ _ ρ
    (constantAt 1 _) (constantAt 0 _))
  exact binaryComp .nodeCode _ _ ρ (constantAt 4 _) (binaryComp .nodeCode _ _ ρ (constantAt 4 _)
    (binaryComp .nodeCode _ _ ρ (constantAt 3 _) (binaryComp .pairCode _ _ ρ l
      (binaryComp .nodeCode _ _ ρ (constantAt 3 _) (binaryComp .pairCode _ _ ρ r test)))))

def syntaxAt (q : Aux.Rows.Test) (x y : Term n) := cons .zero (split (.numeral (index q)) x y)
def objectEq (q : Aux.Rows.Test) (k x y : Term n) :
    Proof Δ (.eq (.binary AuxCode.matrix k (syntaxAt q x y)) (ex (ex (matrix q x y)))) := by
  have e : Proof Δ (.eq (rendered (joinCode (index q) .one .zero)) (relation q .one .zero)) := by
    cases q <;> exact .refl _
  exact (renderedAt _ _).eqTrans ((renderMap ((Budget.atomicAt _ _).eqTrans
    (rawEq (index q) x y))).eqTrans ((renderExists _).eqTrans
      (tagMap 10 ((renderExists _).eqTrans (tagMap 10 ((renderJoin _ _).eqTrans
        (joinMap 9 (Terms.rootOne _).symmEq ((renderJoin _ _).eqTrans
          (joinMap 9 (Terms.rootZero _).symmEq e)))))))))

def signedEq (q : Aux.Rows.Test) (x y : Term n) :
    Proof Δ (.eq (.binary AuxCode.signed (syntaxAt q x y) .zero) (number q x y)) := by
  let s := AuxCode.step
  cases q with
  | equality =>
    have e := MP.right (sourceAt s (cons .zero (split .zero x y)) .zero (Δ := Δ))
    refine (unfoldAt s _ _).eqTrans (branchHit _ 0 ?_)
    exact takeZero _ _ _ _ (MP.left e) (wrapAt 6 (MP.right e))
  | membership =>
    have e := MP.right (sourceAt s (cons .zero (split .one x y)) .zero (Δ := Δ))
    refine (unfoldAt s _ _).eqTrans (branchHit _ 0 ?_)
    exact takeSucc _ _ _ _ (MP.left e) (wrapAt 7 (MP.right e))

end Shell
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
