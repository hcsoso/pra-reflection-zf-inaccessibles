import TimeTravelZF.CertificateSessionMinimumSeedNumberSavedPrefix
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

def applyComp (ctx : Proof Δ (envOk w₀ g₀))
    (left : Proof Δ (expression w₀ (appCode d₀ f₀ v₀)))
    (right : Proof Δ (expression w₀ (appCode a₀ b₀ y₀)))
    (e : Proof Δ (.eq f₀ (Fuel.compose a₀ b₀ x₀)))
    (vals : Proof Δ (.eq (mapped d₀ v₀ x₀) y₀)) :
    Link Δ w₀ g₀ (appCode d₀ f₀ v₀) (appCode a₀ b₀ y₀) := by
  have h := (Template.Unfold.symbol (Δ := Δ) d₀ f₀ v₀ 2).eqTrans e
  have l := MP.right h
  have r := MP.right l
  have p := (binaryComp Base.Equations.rows _ _ _ (MP.right r)
    (pairAt (arity d₀ f₀ v₀ 2) (Template.Unfold.vector d₀ f₀ v₀ 2))).eqTrans vals
  refine ⟨left,right,_,equationRow ctx left right (d := .numeral 2) ?_⟩
  exact finish (j := 2) (skip (by decide : 0 < 2) (skip (by decide : 1 < 2)
    (hit (MP.left h) (applyRead (MP.left l) (MP.left r) p))))

def applyFirst (ctx : Proof Δ (envOk w₀ g₀))
    (left : Proof Δ (expression w₀ (appCode d₀ f₀ (cons x₀ v₀))))
    (right : Proof Δ (expression w₀ x₀))
    (e : Proof Δ (.eq f₀ (cons (.numeral 2) .zero))) :
    Link Δ w₀ g₀ (appCode d₀ f₀ (cons x₀ v₀)) x₀ := by
  let r := cons x₀ v₀
  have h := (Template.Unfold.symbol (Δ := Δ) d₀ f₀ r 1).eqTrans e
  have cell := (binaryComp Base.drop _ _ _ (MP.right h)
    (Template.Unfold.vector d₀ f₀ r 1)).eqTrans (suffixZero _)
  refine ⟨left,right,_,equationRow ctx left right (d := .one) ?_⟩
  exact finish (j := 1) (skip (by decide : 0 < 1) (hit (MP.left h) (MP.left cell)))

def call (x t : Term n) := appCode .one (out t) (cons x .zero)
def ok (hx : Proof Δ (expression w₀ x₀)) (ht : Proof Δ (expression .one t)) :
    Proof Δ (expression w₀ (call x₀ t)) :=
  applicationOk (valid ht) (consArgs hx (nilArgs _))

def first (ctx : Proof Δ (envOk w₀ g₀)) (hx : Proof Δ (expression w₀ x₀)) :
    Link Δ w₀ g₀ (call x₀ (cons .zero .zero)) x₀ :=
  applyFirst ctx (ok hx (variableOk (withinSelf _))) hx (CompileTerm.Checked.literal _)

def nil (x : Term n) :
    Proof Δ (.eq (mapped .one (cons x .zero) (arg .zero)) .zero) :=
  (mapTwo Base.Equations.rows CompileTerm.Checked.empty (.refl _)).eqTrans (Template.Unfold.empty _ _)

def push {l r : Term n} (x a : Term n)
    (h : Proof Δ (.eq (mapped .one (cons x .zero) (arg l)) r)) :
    Proof Δ (.eq (mapped .one (cons x .zero) (arg (cons a l))) (cons (call x a) r)) :=
  (mapTwo Base.Equations.rows (CompileTerm.Checked.child _ _) (.refl _)).eqTrans
    ((Template.Unfold.grow _ _ _ _).eqTrans (mapTwo .nodeCode (.refl _) h))

def unary (ctx : Proof Δ (envOk w₀ g₀)) (hx : Proof Δ (expression w₀ x₀))
    (f : Program 1) (ht : Proof Δ (expression .one t)) :
    Link Δ w₀ g₀ (call x₀ (appCode .one (.numeral (program f)) (cons t .zero)))
      (appCode .one (.numeral (program f)) (cons (call x₀ t) .zero)) :=
  applyComp ctx (ok hx (appOne f ht)) (appOne f (ok hx ht))
    (CompileTerm.Checked.application _ _ _) (push _ _ (nil _))

def binary (ctx : Proof Δ (envOk w₀ g₀)) (hx : Proof Δ (expression w₀ x₀))
    (f : Program 2) (ht : Proof Δ (expression .one t)) (hu : Proof Δ (expression .one u)) :
    Link Δ w₀ g₀ (call x₀ (appCode (.numeral 2) (.numeral (program f)) (cons t (cons u .zero))))
      (appCode (.numeral 2) (.numeral (program f)) (cons (call x₀ t) (cons (call x₀ u) .zero))) :=
  applyComp ctx (ok hx (appTwo f ht hu)) (appTwo f (ok hx ht) (ok hx hu))
    (CompileTerm.Checked.application _ _ _) (push _ _ (push _ _ (nil _)))

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Agree
def zeroArg : Term n := Pattern.expr (Fin.elim0 : Fin 0 → Term n) .zero
def project (x : Term n) := Rule.applyAt (.numeral (program (.proj (n := 3) 0))) x
def emit (t : Term n) := RootCode.guardThree (Leaf.emit t)

def projectLink (ctx : Proof Δ (envOk w₀ g₀)) (hx : Proof Δ (expression w₀ x₀)) :
    Link Δ w₀ g₀ (project x₀) x₀ := by
  have z : Proof Δ (expression w₀ zeroArg) :=
    Pattern.exprProof _ (fun j => Fin.elim0 j) (.zero : Term 0)
  exact applyFirst ctx (applicationOk (fixedSymbol (.proj (n := 3) 0))
    (consArgs hx (consArgs z (consArgs z (nilArgs _))))) hx (nodeNumeral 2 0)

def emitted (ctx : Proof Δ (envOk w₀ g₀)) (hx : Proof Δ (expression w₀ x₀))
    (ht : Proof Δ (expression .one t)) :
    Link Δ w₀ g₀ (Rule.applyAt (emit t) x₀) (call (project x₀) t) := by
  have z : Proof Δ (expression w₀ zeroArg) :=
    Pattern.exprProof _ (fun j => Fin.elim0 j) (.zero : Term 0)
  have sym : Proof Δ (symbolOk (.numeral 3) (Leaf.emit t)) :=
    SeedSymbols.callOne (valid ht) (fixedSymbol (.proj (n := 3) 0))
  let l := cons x₀ (cons zeroArg (cons zeroArg .zero))
  have vals := (Template.Unfold.grow (Δ := Δ) (.numeral 3) l (.numeral (program (.proj (n := 3) 0))) .zero).eqTrans
    (mapTwo .nodeCode (.refl _) (Template.Unfold.empty _ _))
  exact applyComp ctx (applicationOk (RootCode.guardThreeOk _) (consArgs hx (consArgs z
    (consArgs z (nilArgs _))))) (ok (projectLink ctx hx).left ht) (RootCode.yes _ _ sym) vals

end TimeTravelZF.Arithmetic.Certificate.NumberSaved.Action
