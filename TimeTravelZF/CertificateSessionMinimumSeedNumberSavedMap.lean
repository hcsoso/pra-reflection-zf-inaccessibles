import TimeTravelZF.CertificateSessionMinimumSeedNumberSavedAction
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

def vectorAt {m : Nat} (x : Term n) (v : Fin m → Term n) :
    Proof Δ (.eq (mapped .one (cons x .zero) (arg (Pattern.args v)))
      (Pattern.args (fun i => call x (v i)))) := by
  match m with
  | 0 => exact nil x
  | k+1 => exact push x (v 0) (vectorAt (m := k) x (fun i => v i.succ))

structure Reads (Δ : List (Formula n)) (w g x a b : Term n) where
  small : Proof Δ (expression .one a)
  link : Link Δ w g (call x a) b

def act (ctx : Proof Δ (envOk w₀ g₀)) (hx : Proof Δ (expression w₀ x₀))
    {s v : Fin m → Term n} (r : ∀ i, Reads Δ w₀ g₀ x₀ (s i) (v i)) (a : Term m) :
    Reads Δ w₀ g₀ x₀ (expr s a) (expr v a) := by
  match a with
  | .var j => exact r j
  | @Term.app _ j f xs =>
    let p := fun i => act ctx hx r (xs i)
    let z := fun i => expr s (xs i)
    have left := applicationOk (fixedSymbol f) (Pattern.argsProof z (fun i => (p i).small))
    let l := Quote.replaceAll ctx f (xs := fun i => call x₀ (z i)) (ys := fun i => expr v (xs i))
      (fun i => (p i).link)
    exact ⟨left,Quote.chain ctx (applyComp ctx (ok hx left) l.left
      (CompileTerm.Checked.application _ _ _) (vectorAt x₀ z)) l⟩

def packArgs {m : Nat} {s : Fin m → Nat} {v : Fin m → Term n}
    (h : ∀ i, Proof Δ (.eq (.numeral (s i)) (v i))) :
    Proof Δ (.eq (.numeral (Arithmetic.Certificate.vector s)) (Pattern.args v)) := by
  match m with
  | 0 => exact .refl _
  | k+1 => exact (nodeNumeral _ _).eqTrans (mapTwo .nodeCode (h 0)
      (packArgs (m := k) (s := fun i => s i.succ) (v := fun i => v i.succ) (fun i => h i.succ)))

def slot (i : Fin m) := cons (n := n) .zero (.numeral i.val)
def fixed (a : Term m) : Proof Δ (.eq (.numeral (Arithmetic.Certificate.term a)) (expr slot a)) := by
  match a with
  | .var j => exact nodeNumeral 0 j.val
  | @Term.app _ j f xs =>
    have h := packArgs (Δ := Δ) (s := fun i => Arithmetic.Certificate.term (xs i))
      (v := fun i => expr slot (xs i)) (fun i => fixed (xs i))
    exact (nodeNumeral _ _).eqTrans (mapTwo .nodeCode (.refl _)
      ((nodeNumeral _ _).eqTrans (mapTwo .nodeCode (.refl _)
        ((nodeNumeral _ _).eqTrans (mapTwo .nodeCode (.refl _) h)))))

def change (h : Reads Δ w₀ g₀ x₀ a₀ b₀) (e : Proof Δ (.eq t a₀)) :
    Reads Δ w₀ g₀ x₀ t b₀ :=
  ⟨moveExpr e h.small,Quote.cast h.link
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode (mapOne CompileTerm.compiler e.symmEq) (.refl _)))) (.refl _)⟩

def seed (ctx : Proof Δ (envOk w₀ g₀)) (hx : Proof Δ (expression w₀ x₀)) (a : Term 1) :
    Reads Δ w₀ g₀ (project x₀) (.numeral (Arithmetic.Certificate.term a)) (expr (fun _ => x₀) a) := by
  let l := projectLink ctx hx
  have h : ∀ i : Fin 1, Reads Δ w₀ g₀ (project x₀) (slot i) x₀ := by
    refine Fin.cases ?_ (fun i => Fin.elim0 i)
    exact ⟨variableOk (withinSelf _),Quote.chain ctx (first ctx l.left) l⟩
  exact change (act ctx l.left (v := fun _ => x₀) h a) (fixed a)

def finishRead (ctx : Proof Δ (envOk w₀ g₀)) (hx : Proof Δ (expression w₀ x₀))
    (r : Reads Δ w₀ g₀ (project x₀) t u) :
    Link Δ w₀ g₀ (Rule.applyAt (emit t) x₀) u :=
  Quote.chain ctx (emitted ctx hx r.small) r.link

end TimeTravelZF.Arithmetic.Certificate.NumberSaved.Action
