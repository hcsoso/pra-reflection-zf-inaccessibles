import TimeTravelZF.CertificateSessionMinimumSeedNumberSavedStage
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.NumberSaved.Action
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

open TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity renaming wrap → wrapCode
open TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity.Instance (tr step10 step11)
open ChainCode (translate)
open Inaccessible.Induction
def retarget (h : Reads Δ w₀ g₀ x₀ t u) (eq : Proof Δ (.eq u v)) :
    Reads Δ w₀ g₀ x₀ t v := ⟨h.small,Quote.cast h.link (.refl _) eq⟩

def tagNo (num : Bool) := if num then 11 else 10
def depth (num : Bool) (d i : Term n) := if num then Term.unary .succ i else d
def arm (num : Bool) (k e x d i : Term n) :=
  translate e (wrapCode (tagNo num) (.binary .sub k i) x) (depth num d i)

def openOne (num : Bool) (x d i : Term n) :
    Proof Δ (.eq (tr (cons (.numeral (tagNo num)) x) (depth num d i))
      (SeedDenotation.tag (tagNo num) (tr x (depth num d (.unary .succ i))))) := by
  cases num
  · exact step10 _ _
  · exact step11 _ _

def armEq (num : Bool) (e x d : Term n)
    (lt : Proof Δ (Internal.lower k₀ (.unary .succ i))) :
    Proof Δ (.eq (arm num k₀ e x d i)
      (bin .nodeCode (raised e (.numeral (Target.N (tagNo num))))
        (arm num k₀ e x d (.unary .succ i)))) := by
  let j := Term.binary .sub k₀ (.unary .succ i)
  have a := (mapTwo (AuxCode.wrap (tagNo num)) (posDiff lt) (.refl x)).eqTrans (Uniform.Fields.SeedScanner.Arity.nextEq _ _ _)
  have b := (mapTwo InstanceCode.formulaP a (.refl (depth num d i))).eqTrans (openOne num _ d i)
  exact (mapTwo Substitution.raise (.refl e) b).eqTrans (raiseBin e .nodeCode _ _)

def stripStage (num : Bool) : Stage where
  op := tl
  value := arm num
  sub := by
    intro n l k e x d i σ
    cases num <;> simp only [arm,depth,translate,wrapCode,Term.subst_binary,Term.subst_unary,ite_true,
      Bool.false_eq_true,ite_false]
  advance := fun ctx hx lt r => strip ctx hx r (armEq num _ _ _ lt)

def diag (x : Term n) : Proof Δ (.eq (.binary .sub x x) .zero) :=
  (mapTwo .sub (addZero x).symmEq (.refl _)).eqTrans (cancelFirst x .zero)

def stripAll (num : Bool) (k e x d : Term n)
    (ctx : Proof Δ (envOk w₀ g₀)) (hx : Proof Δ (expression w₀ x₀))
    (h : Reads Δ w₀ g₀ x₀ t
      (translate e (wrapCode (tagNo num) k x) (depth num d .zero))) :
    Reads Δ w₀ g₀ x₀ (run tl k t) (translate e x (depth num d k)) := by
  have a : Proof Δ (.eq (wrapCode (tagNo num) k x) (wrapCode (tagNo num) (.binary .sub k .zero) x)) :=
    mapTwo _ (subZero _).symmEq (.refl _)
  let s := retarget h (mapTwo Substitution.raise (.refl e)
    (mapTwo InstanceCode.formulaP a (.refl _)))
  let p := (stripStage num).iterate (k₀ := k) (e := e) (y₀ := x) (d₀ := d) ctx hx s
  have z := (mapTwo (AuxCode.wrap (tagNo num)) (diag (Δ := Δ) k) (.refl x)).eqTrans
    (Uniform.Fields.SeedScanner.Arity.baseEq _ _)
  exact retarget p (mapTwo Substitution.raise (.refl e) (mapTwo InstanceCode.formulaP z (.refl _)))

end TimeTravelZF.Arithmetic.Certificate.NumberSaved.Action
