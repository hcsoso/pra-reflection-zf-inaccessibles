import TimeTravelZF.CertificateSessionMinimumSeedNumberSavedWrap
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

def linkEq (i x : Term n) :
    Proof Δ (.eq (link (.unary .succ i) x)
      (split (.numeral 9) (.binary AuxCode.rep i (link i x)) (link i x))) := by
  let v := Scan.inputs i (link i x) x
  have e := (recStep (Δ := Δ) i x (.proj 0) (AuxCode.link.apply₂ (.proj 0) (.proj 1))).eqTrans
    (binaryComp AuxCode.link _ _ v (.equation (.proj 0 v)) (.equation (.proj 1 v)))
  let z := slots i (link i x)
  exact e.eqTrans ((BodyInduction.appPair 9 AuxCode.rep (.proj 1) z).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (.refl _) (.equation (.proj 1 z)))))

def translatedJoin (e d x y : Term n) :
    Proof Δ (.eq (translate e (split (.numeral 9) x y) d)
      (bin .nodeCode (raised e (.numeral (Target.N 9)))
        (bin .pairCode (translate e x d) (translate e y d)))) :=
  (mapTwo Substitution.raise (.refl e) (step9 x y d)).eqTrans
    ((raiseBin e .nodeCode _ _).eqTrans (appMove _ _ (mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode (raiseBin e .pairCode _ _) (.refl _)))))

def translateEq (e d : Term n) (h : Proof Δ (.eq t u)) :
    Proof Δ (.eq (translate e t d) (translate e u d)) :=
  mapTwo Substitution.raise (.refl e) (mapTwo InstanceCode.formulaP h (.refl d))

def openLink (i x e : Term n) :
    Proof Δ (.eq (translate e (link (.unary .succ i) x) e)
      (bin .nodeCode (raised e (.numeral (Target.N 9)))
        (bin .pairCode (translate e (.binary AuxCode.rep i (link i x)) e)
          (translate e (link i x) e)))) :=
  (translateEq e e (linkEq i x)).eqTrans (translatedJoin e e _ _)

def table (k e x d i : Term n) :=
  translate e (link (.binary .add d (.binary .sub k i)) x) e

def rowsStage : Stage where
  op := Inaccessible.Induction.Transfer.Specialize.rhs
  value := table
  sub := by
    intro n l k e x d i σ
    simp only [table,translate,link,Term.subst_binary]
  advance := by
    intro n Γ w g x k e y d i t ctx hx lt r
    let j := Term.binary .sub k (.unary .succ i)
    have eq := (mapTwo .add (.refl d) (posDiff lt)).eqTrans (addSucc d j)
    have z := translateEq e e (mapTwo AuxCode.rows eq (.refl y))
    exact descend ctx hx r (z.eqTrans (openLink _ _ _))

def rowsAt (ctx : Proof Δ (envOk w₀ g₀)) (hx : Proof Δ (expression w₀ x₀))
    (k d e y : Term n) (h : Reads Δ w₀ g₀ x₀ t (translate e (link (.binary .add d k) y) e)) :
    Reads Δ w₀ g₀ x₀ (run Inaccessible.Induction.Transfer.Specialize.rhs k t) (translate e (link d y) e) := by
  have a := mapTwo AuxCode.rows (mapTwo .add (.refl d) (subZero (Δ := Δ) k).symmEq) (.refl y)
  let h' := retarget h (translateEq e e a)
  let r := rowsStage.iterate (k₀ := k) (e := e) (y₀ := y) (d₀ := d) ctx hx h'
  have endEq := (mapTwo .add (.refl d) (diag (Δ := Δ) k)).eqTrans (addZero _)
  exact retarget r (translateEq e e (mapTwo AuxCode.rows endEq (.refl y)))

end TimeTravelZF.Arithmetic.Certificate.NumberSaved.Action
