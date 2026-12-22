import TimeTravelZF.CertificateSessionMinimumSeedNumberSavedProject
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


open Inaccessible.Induction.Transfer

open TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity renaming wrap → wrapCode
open TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity.Instance (underRemaining)
open Template (Row)
variable {j : Term n}

def offset (d e j : Term n) := Term.binary .sub (.binary .sub d e) (.unary .succ j)
def total (hi : Proof Δ (Internal.lower d₀ e))
    (hj : Proof Δ (Internal.lower (.binary .sub d₀ e) (.unary .succ j))) :
    Proof Δ (.eq (.binary .add (.unary .succ (.binary .add e j)) (offset d₀ e j)) d₀) :=
  (mapTwo .add (addSucc _ _).symmEq (.refl _)).eqTrans
    ((addAssoc _ _ _).eqTrans ((mapTwo .add (.refl _) hj).eqTrans hi))

def expose (d e : Term n) :
    Proof Δ (.eq (.binary AuxCode.base d e)
      (wrapCode 10 (.unary .succ d) (link d (.binary AuxCode.payload d e)))) := by
  let v := slots d e
  have a : Proof Δ (.eq (.app (.proj 0) v) d) := .equation (.proj 0 v)
  exact binaryComp (AuxCode.wrap 10) _ _ v (unaryComp .succ _ v a)
    (binaryComp AuxCode.rows _ _ v a (.refl _))

def opened (ctx : Proof Δ (envOk w₀ g₀)) (hx : Proof Δ (expression w₀ x₀))
    (d e i : Term n)
    (h : Reads Δ w₀ g₀ x₀ t
      (translate (.unary .succ i) (wrapCode 11 i (.binary AuxCode.base d e)) .one)) :
    Reads Δ w₀ g₀ x₀ (run tl (.unary .succ d) (run tl i t))
      (translate (.unary .succ i) (link d (.binary AuxCode.payload d e)) (.unary .succ i)) := by
  let r := stripAll true i (.unary .succ i) (.binary AuxCode.base d e) .zero ctx hx h
  let a := retarget r (translateEq (.unary .succ i) (.unary .succ i) (expose d e))
  exact stripAll false (.unary .succ d) (.unary .succ i) (link d (.binary AuxCode.payload d e))
    (.unary .succ i) ctx hx a

def startAt (ctx : Proof Δ (envOk w₀ g₀)) (adm : Proof Δ (Uniform.admissible d₀ e))
    (hi : Proof Δ (Internal.lower d₀ (.unary .succ i)))
    (hx : Proof Δ (expression w₀ x₀)) (hw : Proof Δ (.eq w₀ (.unary .succ d₀)))
    (p : Row Δ w₀ g₀ (equals (expr (fun _ : Fin 1 => x₀) (NumberSaved.start (.var 0)))
      (translate (.unary .succ i) (wrapCode 11 i (.binary AuxCode.base d₀ e)) .one))) :
    Reads Δ w₀ g₀ (project x₀) (NumberSaved.root d₀ i (.var (n := 1) 0))
      (translate (.unary .succ i) (link d₀ (.binary AuxCode.payload d₀ e)) (.unary .succ i)) := by
  let r := seed ctx hx (NumberSaved.start (.var 0))
  have a := underRemaining hi (Uniform.Fields.SeedScanner.Arity.base adm)
  have v := (mapTwo Expression.valid (.refl _) hw).eqTrans a
  let q := Quote.chain ctx r.link ⟨r.link.right,v,p⟩
  exact opened ctx (projectLink ctx hx).left d₀ e i ⟨r.small,q⟩

def readBack (ctx : Proof Δ (envOk w₀ g₀)) (adm : Proof Δ (Uniform.admissible d₀ e))
    (hi : Proof Δ (Internal.lower d₀ (.unary .succ i)))
    (hj : Proof Δ (Internal.lower (.binary .sub d₀ (.unary .succ i)) (.unary .succ j)))
    (hx : Proof Δ (expression w₀ x₀)) (hw : Proof Δ (.eq w₀ (.unary .succ d₀)))
    (p : Row Δ w₀ g₀ (equals (expr (fun _ : Fin 1 => x₀) (NumberSaved.start (.var 0)))
      (translate (.unary .succ i) (wrapCode 11 i (.binary AuxCode.base d₀ e)) .one))) :
    Row Δ w₀ g₀ (equals (Rule.applyAt (emit (.binary getDefault
      (NumberSaved.saved d₀ i (.var (n := 1) 0)) j)) x₀)
        (cons .zero (.unary .succ (.binary .add (.unary .succ i) j)))) := by
  let a := Term.unary .succ i
  let x := Term.binary AuxCode.payload d₀ e
  let h := startAt ctx adm hi hx hw p
  let l := (projectLink ctx hx).left
  let b := retarget h (translateEq a a (mapTwo AuxCode.rows (total hi hj).symmEq (.refl x)))
  let z := rowsAt ctx l (offset d₀ a j) (.unary .succ (.binary .add a j)) a x b
  let r := select ctx l a j x z
  exact (finishRead ctx hx (change r (Prefix.savedAt hj))).row

end TimeTravelZF.Arithmetic.Certificate.NumberSaved.Action
