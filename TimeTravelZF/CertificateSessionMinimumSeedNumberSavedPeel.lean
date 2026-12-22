import TimeTravelZF.CertificateSessionMinimumRowIteration
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineArityInstanceEq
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
open Inaccessible.Induction.Transfer
open MenuSaved (single)

open Script.Scan (tl liveEq needOne)
open Lifting (listEq listTail appParts)
open ClaimCode.Path (raised raiseApp vectorNil vectorCons appMove)


def bin (f : Program 2) (x y : Term n) :=
  appCode (.numeral 2) (.numeral (program f)) (cons x (cons y .zero))

def raiseBin (d : Term n) (f : Program 2) (x y : Term n) :
    Proof Δ (.eq (raised d (bin f x y)) (bin f (raised d x) (raised d y))) :=
  (raiseApp _ _ _ _).eqTrans (appMove _ _ ((vectorCons _ _ _).eqTrans
    (mapTwo .nodeCode (.refl _) ((vectorCons _ _ _).eqTrans
      (mapTwo .nodeCode (.refl _) (vectorNil _))))))

def parts {f : Program 2} (h : Proof Δ (expression w₀ (bin f a₀ b₀))) :
    Proof Δ (.conj (expression w₀ a₀) (expression w₀ b₀)) := by
  have a := (appParts h).conjRight
  have v := liveEq (listEq (Δ := Δ) a₀ (cons b₀ .zero) w₀) (liveEq a.symmEq (.succNotZero _))
  exact .conjIntro (needOne v) (needOne (liveEq (listEq b₀ .zero w₀) (listTail v)))

def strip (ctx : Proof Δ (envOk w₀ g₀)) (hx : Proof Δ (expression w₀ x₀))
    (h : Reads Δ w₀ g₀ x₀ t u) (e : Proof Δ (.eq u (bin .nodeCode a₀ b₀))) :
    Reads Δ w₀ g₀ x₀ (.unary (single tl) t) b₀ := by
  let r := Quote.cast h.link (.refl _) e
  let p := go tl ctx hx (show Reads Δ w₀ g₀ x₀ t (bin .nodeCode a₀ b₀) from ⟨h.small,r⟩)
  let σ := slots a₀ b₀
  have a := parts r.right
  have okv : ∀ j, Proof Δ (expression w₀ (σ j)) :=
    Fin.cases a.conjLeft (Fin.cases a.conjRight (fun j => Fin.elim0 j))
  exact ⟨p.small,Quote.chain ctx p.link (Quote.fixed ctx okv (Script.Scan.tailEq (.var 0) (.var 1)))⟩

def descend (ctx : Proof Δ (envOk w₀ g₀)) (hx : Proof Δ (expression w₀ x₀))
    (h : Reads Δ w₀ g₀ x₀ t u) (e : Proof Δ (.eq u (bin .nodeCode a₀ (bin .pairCode b₀ c₀)))) :
    Reads Δ w₀ g₀ x₀ (.unary (single Specialize.rhs) t) c₀ := by
  let r := Quote.cast h.link (.refl _) e
  let p := go Specialize.rhs ctx hx
    (show Reads Δ w₀ g₀ x₀ t (bin .nodeCode a₀ (bin .pairCode b₀ c₀)) from ⟨h.small,r⟩)
  have a := parts r.right
  have b := parts a.conjRight
  let σ : Fin 3 → Term n := Fin.cases a₀ (Fin.cases b₀ (Fin.cases c₀ Fin.elim0))
  have okv : ∀ j, Proof Δ (expression w₀ (σ j)) :=
    Fin.cases a.conjLeft (Fin.cases b.conjLeft (Fin.cases b.conjRight (fun j => Fin.elim0 j)))
  have law : Proof (n := 3) [] (.eq (Specialize.rhs (.binary .nodeCode (.var 0)
      (.binary .pairCode (.var 1) (.var 2)))) (.var 2)) :=
    (mapOne .rightCode (Script.Scan.tailEq _ _)).eqTrans (pairFields.right _ _)
  exact ⟨p.small,Quote.chain ctx p.link (Quote.fixed ctx okv law)⟩

end TimeTravelZF.Arithmetic.Certificate.NumberSaved.Action
