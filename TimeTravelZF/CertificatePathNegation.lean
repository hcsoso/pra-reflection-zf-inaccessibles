import TimeTravelZF.CertificatePathFormulaInvariant

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

open TreeScan.Travel.Inputs.Archive.Links (compatible sourceF)
open TreeScan.Travel.Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open Pattern (index up)
open Inaccessible.Induction.NumericBridge (quoted)

open TreeScan.Travel (fst snd)
open Target (unaryEq binaryEq)


open TreeScan.Travel.Agreement hiding project
open Walk (Action)
variable {t z : Term n}

open Template (Row Ambient pairMove)
open Template.Standard (Admissible)
variable {σ : Pattern.Slots n 2}

open Recover (ref)
open TreeScan (incBound withinFromSub extendBound)

open Fusion (admissible lifted)
open Script.Scan (nonzeroTerm liveEq)

open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
variable {g : Term n}

namespace ArithmeticRead
variable {m : Nat} {xs : Fin m → Term n} {p q u v : Term n}
open TupleSyntax (arithmetic bin)

namespace Logic
open Translation (split)
variable {e : Term n} {back : Bool}

open Maximal (existsCode)
open Assembly (row)

def invCast (l : Proof Δ (.eq x a)) (r : Proof Δ (.eq y b)) (h : Proof Δ (invariant w g a b p)) :
    Proof Δ (invariant w g x y p) := by
  refine .conjIntro (Translation.moveWell l h.conjLeft)
    (.conjIntro (Translation.moveWell r h.conjRight.conjLeft) (.impIntro ?_))
  have v := applyInvariant (g := g) (w := w) (Δ := envOk w g :: Δ)
    (.logical (.premise .zero)) (PRA.under _ h)
  exact (retarget (PRA.under _ l) (PRA.under _ r) v).conjRight.conjRight

def invCode (e : Proof Δ (.eq q p)) (h : Proof Δ (invariant w g a b p)) :
    Proof Δ (invariant w g a b q) := by
  refine .conjIntro h.conjLeft (.conjIntro h.conjRight.conjLeft (.impIntro ?_))
  have v := applyInvariant (g := g) (w := w) (Δ := envOk w g :: Δ)
    (.logical (.premise .zero)) (PRA.under _ h)
  exact (recode (PRA.under _ e) v).conjRight.conjRight

def negCtx (g a b : Term n) := cons b (cons (Assembly.neg a) g)

def negCode (w g a b p : Term n) :=
  let k := cons (Assembly.neg a) g
  let h := negCtx g a b
  let use := row w h a 2 (cons p (firstCode w k b))
  let bad := row w h bottom 2 (cons (atDepth w g (Assembly.neg a) [b]) use)
  let deny := row w k (Assembly.neg b) 1 bad
  row w g (arrow (Assembly.neg a) (Assembly.neg b)) 1 deny

def negative (h : Proof Δ (invariant w (negCtx g a b) b a p)) :
    Proof Δ (invariant w g (Assembly.neg a) (Assembly.neg b) (negCode w g a b p)) := by
  have ha := h.conjRight.conjLeft
  have hb := h.conjLeft
  refine .conjIntro (negOk ha) (.conjIntro (negOk hb) (.impIntro ?_))
  let H := envOk w g
  have ctx : Proof (H :: Δ) H := .logical (.premise .zero)
  have oa := PRA.under H ha
  have ob := PRA.under H hb
  have k := extendEnv (negOk oa) ctx
  have m := extendEnv ob k
  have r := (PRA.under H h.conjRight.conjRight).impElim m
  have v := applyRow m oa r (premise k ob)
  have bad := applyRow m (bottomOk w) (underPrefix [b] (g := g) m (negOk oa)) v
  exact introArithmetic ctx (negOk oa) (negOk ob) (introArithmetic k ob (bottomOk w) bad)

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path