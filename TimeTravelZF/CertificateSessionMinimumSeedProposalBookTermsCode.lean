import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsSame
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan
open TreeScan.Travel (fst snd pair plus)
open TreeScan.Travel.Agreement hiding project
open TreeScan.Travel.Inputs
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TupleCode (first rest)
open Uniform.Fields.SeedScanner.Sequence (headEq restEq)
open Script.Scan (nonzeroTerm liveEq needLive)
open Descend (arg deny)
open Traversal (choose)
open BodyInduction (twice minusTwo)
open ArityProgram (termArity)
variable {n m : Nat} {Δ : List (Formula n)}
variable {x y z a b c d e i f k s l t h j w u v g r B : Term n} {P : Program 2}
set_option maxRecDepth 7500
set_option maxHeartbeats 650000
set_option pp.maxSteps 140
attribute [local irreducible] Arithmetic.Certificate.program
open BodyInduction (termStep entry appTag appPair)
open ValueProgram (graphs)
open TreeScan.Rename (shapeTerm)
open ZF.Bisimulation (templates)
open Aux Aux.Replay
namespace EvaluationAt
open BodyInduction.Read (payload allowance top read)
variable {j : Nat} {ρ : Fin 3 → Term n} {p q u : Program 3}

def fixed (ρ : Fin 3 → Term n) (A : ZF.Formula) :
    Proof Δ (.eq (.app (fixedZF 3 A) ρ) (shapeTerm 0 Term.numeral A)) := by
  match A with
  | .eq i j => exact (appPair 0 _ _ _).eqTrans (Elevate.joinMap 0 (constantAt i ρ) (constantAt j ρ))
  | .mem i j => exact (appPair 1 _ _ _).eqTrans (Elevate.joinMap 1 (constantAt i ρ) (constantAt j ρ))
  | .neg a => exact (appTag 2 _ ρ).eqTrans (Elevate.tagMap 2 (fixed ρ a))
  | .conj a b => exact (appPair 3 _ _ ρ).eqTrans (Elevate.joinMap 3 (fixed ρ a) (fixed ρ b))
  | .ex a =>
    rw [shapeTerm,Shape.extendNumeral]
    exact (appTag 4 _ ρ).eqTrans (Elevate.tagMap 4 (fixed ρ a))
termination_by structural A

def skip (k : Nat) (e : Proof Δ (.eq (.app p ρ) (.numeral j))) (hk : k-j = 0)
    (h : Proof Δ (.eq (.app u ρ) x)) :
    Proof Δ (.eq (.app (ifLt p (constNat 3 k) q u) ρ) x) := by
  have eq := (binaryComp .sub _ _ ρ (constantAt k _) e).eqTrans (BodyInduction.difference k j)
  rw [hk] at eq
  exact takeZero _ _ _ ρ eq h

def hit (e : Proof Δ (.eq (.app p ρ) (.numeral j)))
    (h : Proof Δ (.eq (.app q ρ) x)) :
    Proof Δ (.eq (.app (ifLt p (constNat 3 (j+1)) q u) ρ) x) := by
  have eq := (binaryComp .sub _ _ ρ (constantAt (j+1) _) e).eqTrans (BodyInduction.difference (j+1) j)
  rw [Nat.add_sub_cancel_left] at eq
  exact takeSucc _ _ _ ρ (i := .zero) eq h


def select (j : Nat) (lt : j < 2) (t B r : Term n) :
    Proof Δ (.eq (source t B r (.numeral j))
      (.app (BodyInduction.Value.branch j) (BodyInduction.Read.args termStep t r B))) := by
  let σ := BodyInduction.Read.args termStep t r B
  have e := (courseEquation (Δ := Δ) termStep (pair t r) B).eqTrans
    (binaryComp .pairCode (BodyInduction.Value.branch 0) (BodyInduction.Value.branch 1) σ (.refl _) (.refl _))
  match j with
  | 0 => exact (zeroBranch _ _).eqTrans ((mapOne .leftCode e).eqTrans (pairFields.left _ _))
  | 1 => exact (succBranch _ _ _).eqTrans ((mapOne .rightCode e).eqTrans (pairFields.right _ _))
  | _+2 => omega

def variableGraph (j : Nat) (lt : j < 2) (x B r : Term n) :
    Proof Δ (.eq (graph (tagTerm 0 x) B r (.numeral j))
      (.unary AuxCode.same (pair (.numeral j) (plus x (offset B r))))) := by
  let σ := BodyInduction.Read.args termStep (tagTerm 0 x) r B
  have e := BodyInduction.Read.top (Δ := Δ) termStep 0 x r B
  have off : Proof Δ (.eq (.app BodyInduction.Value.offset σ) (offset B r)) :=
    binaryComp .add _ _ σ (constantAt 2 σ)
      (binaryComp .sub _ _ σ (.equation (.proj 2 σ)) (allowance _ _ _ _))
  have eq : Proof Δ (.eq (source (tagTerm 0 x) B r (.numeral j))
      (joinCode 0 (.numeral j) (plus x (offset B r)))) := by
    refine (select j lt _ _ _).eqTrans ?_
    unfold BodyInduction.Value.branch
    exact hit e ((appPair 0 _ _ σ).eqTrans (Elevate.joinMap 0 (constantAt j σ)
      (binaryComp .add _ _ σ (BodyInduction.Read.payload _ _ _ _ _) off)))
  exact (mapOne (Source.render templates) eq).eqTrans (sameRaw _ _)

def literal (A : ZF.Formula) := Shape.code (Term.numeral : Nat → Term n) Shape.literal 0
  (F.embed (templates.translate A))

def zeroGraph (j : Nat) (lt : j < 2) (x B r : Term n) :
    Proof Δ (.eq (graph (tagTerm 1 x) B r (.numeral j)) (literal (graphs.zero j))) := by
  have e := BodyInduction.Read.top (Δ := Δ) termStep 1 x r B
  have eq := select (Δ := Δ) j lt (tagTerm 1 x) B r
  unfold BodyInduction.Value.branch at eq
  exact (mapOne (Source.render templates) (eq.eqTrans
    (skip 1 e rfl (hit e (fixed _ (graphs.zero j)))))).eqTrans (Shape.rendered _ _ _ _)

end EvaluationAt

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
