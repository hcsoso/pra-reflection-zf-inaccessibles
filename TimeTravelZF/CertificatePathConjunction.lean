import TimeTravelZF.CertificatePathNegation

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

def andCtx (g a x : Term n) := cons (Assembly.conj a x) g

def andCode (w g a b x y p q : Term n) :=
  let k := andCtx g a x
  let h := firstCode w g (Assembly.conj a x)
  let l := row w k b 2 (cons p (row w k a 3 h))
  let r := row w k y 2 (cons q (row w k x 4 h))
  let both := row w k (Assembly.conj b y) 11 (cons l r)
  row w g (arrow (Assembly.conj a x) (Assembly.conj b y)) 1 both

def conjunction (l : Proof Δ (invariant w (andCtx g a x) a b p))
    (r : Proof Δ (invariant w (andCtx g a x) x y q)) :
    Proof Δ (invariant w g (Assembly.conj a x) (Assembly.conj b y) (andCode w g a b x y p q)) := by
  have s := andOk l.conjLeft r.conjLeft
  have t := andOk l.conjRight.conjLeft r.conjRight.conjLeft
  refine .conjIntro s (.conjIntro t (.impIntro ?_))
  let H := envOk w g
  have ctx : Proof (H :: Δ) H := .logical (.premise .zero)
  have k := extendEnv (PRA.under H s) ctx
  have h := premise ctx (PRA.under H s)
  have u := PRA.under H l.conjRight.conjLeft
  have v := PRA.under H r.conjRight.conjLeft
  have left := applyRow k u ((PRA.under H l.conjRight.conjRight).impElim k)
    (leftRow k (PRA.under H l.conjLeft) h)
  have right := applyRow k v ((PRA.under H r.conjRight.conjRight).impElim k)
    (rightRow k (PRA.under H r.conjLeft) h)
  exact introArithmetic ctx (PRA.under H s) (PRA.under H t) (pairRow k u v left right)

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path