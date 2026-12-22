import TimeTravelZF.CertificateSessionMinimumSeedNumberSavedRows
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.NumberSaved.Action
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel.Agreement hiding project link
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



open Template.Unfold (finish skip hit arity mapped applyRead grow)
open Base.Equations (result rows)
open CompileTerm.Checked (out arg valid)
open Uniform.Fields.SeedScanner
variable {a₀ b₀ c₀ d₀ x₀ y₀ z₀ w₀ g₀ v₀ f₀ : Term n}

open Pattern (expr)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Agree

open RootCut (four)
open GroupCode (operation)
open Inaccessible.Induction.Transfer (Specialize.rhs)
open MenuSaved (single)

open Script.Scan (tl liveEq needOne)
open Lifting (listEq listTail appParts)
open ClaimCode.Path (raised raiseApp vectorNil vectorCons appMove)


attribute [local irreducible] Arithmetic.Certificate.program
set_option maxRecDepth 7800
variable {k₀ : Term n}

open TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity (link)
open TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity.Instance (tr step10 step11 step9 step5)
open ChainCode (translate)
open Inaccessible.Induction

open Translation (split)
open Inaccessible.Induction.Transfer (Specialize.lhs)
variable {j₀ : Term n}


open Inaccessible.Induction.Transfer (Specialize.valueAt)
open ClaimCode.Path (raiseRef)
open Recover (ref)
open SeedDenotation (arithmetic)


def uni (f : Program 1) (x : Term n) := appCode .one (.numeral (program f)) (cons x .zero)
def mark (e : Term n) (j : Nat) := raised e (.numeral (Target.N j))

def free (e j : Term n) :
    Proof Δ (.eq (raised e (SeedDenotation.arithmetic (cons .zero (.binary .add e j)) e))
      (uni Transfer.Literal.program (ref (.unary .succ (.binary .add e j))))) := by
  let k := Term.binary .add e j
  have ge := Recover.small (Δ := Δ) (withinOf (.refl k))
  have ok := SeedDenotation.freeEq (Δ := Δ) k e ge
  have eq := (mapTwo .add (mapOne .succ (cancelFirst (Δ := Δ) e j)) (.refl e)).eqTrans
    ((succAdd j e).eqTrans (mapOne .succ (addComm j e)))
  have argEq := (raiseRef (Δ := Δ) e (.unary .succ (.binary .sub k e))).eqTrans
    (mapTwo .nodeCode (.refl _) eq)
  exact (mapTwo Substitution.raise (.refl e) ok).eqTrans
    ((raiseApp _ _ _ _).eqTrans (appMove _ _ ((vectorCons _ _ _).eqTrans
      (mapTwo .nodeCode argEq (vectorNil _)))))

def tagMove (a : Term n) (h : Proof Δ (.eq t u)) :
    Proof Δ (.eq (bin .nodeCode a t) (bin .nodeCode a u)) :=
  appMove _ _ (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode h (.refl _)))

def joinMove (a b : Term n) (h : Proof Δ (.eq t u)) :
    Proof Δ (.eq (bin .nodeCode a (bin .pairCode t b)) (bin .nodeCode a (bin .pairCode u b))) :=
  tagMove a (appMove _ _ (mapTwo .nodeCode h (.refl _)))

def headShape (e k : Term n) := bin .nodeCode (mark e 5)
  (bin .pairCode (uni Transfer.Literal.program (ref (.unary .succ k))) (raised e (target .zero)))

def headEq (e j : Term n) :
    Proof Δ (.eq (translate e (split (.numeral 5) (cons .zero (.binary .add e j)) .zero) e)
      (headShape e (.binary .add e j))) :=
  (mapTwo Substitution.raise (.refl e) (step5 _ _ _)).eqTrans
    ((raiseBin e .nodeCode _ _).eqTrans (tagMove _ ((raiseBin e .pairCode _ _).eqTrans
      (appMove _ _ (mapTwo .nodeCode (free e j) (.refl _))))))

def other (k : Term n) := Term.unary AuxCode.same (.binary .pairCode (.unary .succ k) .zero)
def repEq (k b : Term n) :
    Proof Δ (.eq (.binary AuxCode.rep k b)
      (cons (.numeral 10) (split (.numeral 9)
        (split (.numeral 5) (cons .zero k) .zero) (other k)))) := by
  let v := slots k b
  have i : Proof Δ (.eq (.app (.proj 0) v) k) := .equation (.proj 0 v)
  have z : Proof Δ (.eq (.app (.zero 2) v) .zero) := .equation (.zero v)
  have ev := wrapAt 5 (binaryComp .pairCode _ _ v (wrapAt 0 i) z)
  have ea := binaryComp .pairCode _ _ v (unaryComp .succ _ v i) z
  exact wrapAt 10 (wrapAt 9 (binaryComp .pairCode _ _ v ev (unaryComp AuxCode.same _ v ea)))

def shape (e k x : Term n) := bin .nodeCode (mark e 9)
  (bin .pairCode (bin .nodeCode (mark e 10)
    (bin .nodeCode (mark e 9) (bin .pairCode (headShape e k) (translate e (other k) e))))
    (translate e (link k x) e))

def shapeEq (e j x : Term n) :
    Proof Δ (.eq (translate e (link (.unary .succ (.binary .add e j)) x) e)
      (shape e (.binary .add e j) x)) := by
  let k := Term.binary .add e j
  let a := split (.numeral 5) (cons .zero k) .zero
  let body := split (.numeral 9) a (other k)
  have op := (translateEq e e (repEq (Δ := Δ) k (link k x))).eqTrans
    (mapTwo Substitution.raise (.refl e) (step10 body e))
  have view := op.eqTrans ((raiseBin e .nodeCode _ _).eqTrans
    (tagMove _ ((translatedJoin e e a (other k)).eqTrans (joinMove _ _ (headEq e j)))))
  exact (openLink k x e).eqTrans (joinMove _ _ view)

end TimeTravelZF.Arithmetic.Certificate.NumberSaved.Action
