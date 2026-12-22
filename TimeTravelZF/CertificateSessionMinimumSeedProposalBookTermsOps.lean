import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsCode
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
open BodyInduction.Read (allowance)
variable {j : Nat} {ρ : Fin 3 → Term n} {p q u : Program 3}

def leftEq (t B r : Term n) :
    Proof Δ (.eq (fst (entry termStep t r B)) (source t B r .zero)) :=
  (zeroBranch _ _).symmEq
def rightEq (t B r : Term n) :
    Proof Δ (.eq (snd (entry termStep t r B)) (source t B r .one)) :=
  (succBranch _ _ _).symmEq

def ex (h : Proof Δ (.eq (.app p ρ) x)) :
    Proof Δ (.eq (.app (Schema.exP p) ρ) (tagTerm 4 x)) :=
  (appTag 4 _ ρ).eqTrans (Elevate.tagMap 4 h)

def both (l : Proof Δ (.eq (.app p ρ) x)) (r : Proof Δ (.eq (.app q ρ) y)) :
    Proof Δ (.eq (.app (Schema.conjP p q) ρ) (joinCode 3 x y)) :=
  (appPair 3 _ _ ρ).eqTrans (Elevate.joinMap 3 l r)

def renderBoth (x : Term n) (A : ZF.Formula) :
    Proof Δ (.eq (TreeScan.rendered (joinCode 3 x (shapeTerm 0 Term.numeral A)))
      (targetJoin (TreeScan.rendered x) (literal A))) :=
  (renderJoin _ _).eqTrans (Elevate.joinMap 9 (.refl _) (Shape.rendered _ _ _ _))

def succGraph (j : Nat) (lt : j < 2) (B : Term n)
    (cap : Proof Δ (Internal.lower r (BodyInduction.twice (tagTerm 2 x)))) :
    Proof Δ (.eq (graph (tagTerm 2 x) B r (.numeral j))
      (tagTerm 10 (targetJoin (graph x B (.unary .pred r) .zero) (literal (graphs.succ j))))) := by
  let a := tagTerm 2 x
  have key := underBinder (extendBound cap (BodyInduction.baseFit a)) (rightBound _ _)
  have rd := BodyInduction.Read.read (BodyInduction.Read.payload termStep 2 x r B)
    (unaryComp .pred _ _ (allowance termStep a r B)) key
  have u := (unaryComp .leftCode _ _ rd).eqTrans (leftEq _ _ _)
  have e := BodyInduction.Read.top (Δ := Δ) termStep 2 x r B
  have eq := select (Δ := Δ) j lt a B r
  unfold BodyInduction.Value.branch at eq
  have p := eq.eqTrans (skip 1 e rfl (skip 2 e rfl (hit e (ex (both u (fixed _ (graphs.succ j)))))))
  exact (mapOne (Source.render templates) p).eqTrans ((renderExists _).eqTrans
    (Elevate.tagMap 10 (renderBoth _ _)))

def operation (k j : Nat) := if k = 3 then graphs.add j else graphs.mul j
def binaryGraph (j : Nat) (lt : j < 2) (B : Term n) (k : Nat) (lo : 3 ≤ k) (hi : k < 5)
    (cap : Proof Δ (Internal.lower r (BodyInduction.twice (joinCode k x y)))) :
    Proof Δ (.eq (graph (joinCode k x y) B r (.numeral j))
      (tagTerm 10 (tagTerm 10 (targetJoin (graph x B (minusTwo r) .one)
        (targetJoin (graph y B (minusTwo r) .zero) (literal (operation k j))))))) := by

  have p := BodyInduction.Read.payload (Δ := Δ) termStep k (pair x y) r B
  have t := binaryComp .sub _ _ _ (allowance (Δ := Δ) termStep (joinCode k x y) r B) (constantAt 2 _)
  have el := BodyInduction.Read.read ((unaryComp .leftCode _ _ p).eqTrans (pairFields.left x y)) t
    (BodyInduction.binaryKey cap (Translation.lhsLt _ _ _))
  have er := BodyInduction.Read.read ((unaryComp .rightCode _ _ p).eqTrans (pairFields.right x y)) t
    (BodyInduction.binaryKey cap (Translation.rhsLt _ _ _))
  have L := (unaryComp .rightCode _ _ el).eqTrans (rightEq _ _ _)
  have R := (unaryComp .leftCode _ _ er).eqTrans (leftEq _ _ _)
  have e := BodyInduction.Read.top (Δ := Δ) termStep k (pair x y) r B
  have eq := select (Δ := Δ) j lt (joinCode k x y) B r
  unfold BodyInduction.Value.branch at eq
  have out : Proof Δ (.eq (source (joinCode k x y) B r (.numeral j)) (tagTerm 4 (tagTerm 4
      (joinCode 3 (source x B (minusTwo r) .one)
        (joinCode 3 (source y B (minusTwo r) .zero) (shapeTerm 0 Term.numeral (operation k j))))))) := by
    have child := ex (ex (both L (both R (fixed _ (operation k j)))))
    refine eq.eqTrans (skip 1 e (by omega) (skip 2 e (by omega) (skip 3 e (by omega) ?_)))
    match k with
    | 3 => exact hit e child
    | 4 => exact skip 4 e rfl child
    | 0 | 1 | 2 | _+5 => omega
  exact (mapOne (Source.render templates) out).eqTrans ((renderExists _).eqTrans
    (Elevate.tagMap 10 ((renderExists _).eqTrans (Elevate.tagMap 10 ((renderJoin _ _).eqTrans
      (Elevate.joinMap 9 (.refl _) (renderBoth _ _)))))))

end EvaluationAt

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
