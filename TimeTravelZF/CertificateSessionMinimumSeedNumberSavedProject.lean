import TimeTravelZF.CertificateSessionMinimumSeedNumberSavedValue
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

def leftOf (a b c : Term n) (h : Proof Δ (.eq t (.binary .nodeCode a (.binary .pairCode b c)))) :
    Proof Δ (.eq (Specialize.lhs t) b) :=
  (mapOne .leftCode ((mapOne .rightCode (mapOne .pred h)).eqTrans (Script.Scan.tailEq _ _))).eqTrans
    (pairFields.left _ _)

def payload (a b c d h i x : Term n) :=
  Term.binary .nodeCode a (.binary .pairCode (.binary .nodeCode b
    (.binary .nodeCode a (.binary .pairCode
      (.binary .nodeCode c (.binary .pairCode (Literal.numeral x) d)) h))) i)

def decode (a b c d h i x : Term n) :
    Proof Δ (.eq (Specialize.valueAt (Specialize.lhs (payload a b c d h i x))) x) := by
  let u := Term.binary .nodeCode c (.binary .pairCode (Literal.numeral x) d)
  let v := Term.binary .nodeCode a (.binary .pairCode u h)
  have r := leftOf (Δ := Δ) a (.binary .nodeCode b v) i (.refl _)
  have q := (mapOne .rightCode (mapOne .pred r)).eqTrans (Script.Scan.tailEq _ _)
  have k := leftOf c (Literal.numeral x) d (leftOf a u h q)
  exact (mapTwo numberAt (.refl .zero) k).eqTrans (Literal.atFrame _ _)

def values (e k x : Term n) : Fin 7 → Term n :=
  Fin.cases (mark e 9) (Fin.cases (mark e 10) (Fin.cases (mark e 5)
    (Fin.cases (raised e (target .zero)) (Fin.cases (translate e (other k) e)
      (Fin.cases (translate e (link k x) e) (Fin.cases (ref (.unary .succ k)) Fin.elim0))))))

def singlePart {f : Program 1} (h : Proof Δ (expression w₀ (uni f t))) :
    Proof Δ (expression w₀ t) :=
  needOne (liveEq (listEq _ _ _) (liveEq (appParts h).conjRight.symmEq (.succNotZero _)))

def valuesOk {k x : Term n} (p : Proof Δ (expression w₀ (shape e k x))) :
    ∀ j, Proof Δ (expression w₀ (values e k x j)) := by
  have a := parts p
  have b := parts a.conjRight
  have c := parts b.conjLeft
  have d := parts (parts c.conjRight).conjRight
  have f := parts d.conjLeft
  have z := parts f.conjRight
  exact Fin.cases a.conjLeft (Fin.cases c.conjLeft (Fin.cases f.conjLeft
    (Fin.cases z.conjRight (Fin.cases d.conjRight (Fin.cases b.conjRight
      (Fin.cases (singlePart z.conjLeft) (fun j => Fin.elim0 j)))))))

def select (ctx : Proof Δ (envOk w₀ g₀)) (hx : Proof Δ (expression w₀ x₀))
    (e j x : Term n)
    (h : Reads Δ w₀ g₀ x₀ (run Specialize.rhs i t)
      (translate e (link (.unary .succ (.binary .add e j)) x) e)) :
    Reads Δ w₀ g₀ x₀ (Prefix.row i t) (ref (.unary .succ (.binary .add e j))) := by
  let p := retarget h (shapeEq e j x)
  let z := row ctx hx p
  let r := Quote.fixed ctx (valuesOk p.link.right)
    (decode (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))
  exact ⟨z.small,Quote.chain ctx z.link r⟩

end TimeTravelZF.Arithmetic.Certificate.NumberSaved.Action
