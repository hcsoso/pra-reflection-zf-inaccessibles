import TimeTravelZF.CertificatePathConjunction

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

def exCtx (g a : Term n) := cons a (outerCtx (cons (existsCode a) g))

def exCode (w g a b p : Term n) :=
  let k := cons (existsCode a) g
  let h := exCtx g a
  let u := Term.unary .succ w
  let body := row u h b 2 (cons p (firstCode u (outerCtx k) a))
  let pack := row u h (existsCode (.binary Shift.form b .one)) 12 (cons Recover.fresh body)
  let result := row w k (existsCode b) 7 (cons (firstCode w g (existsCode a)) pack)
  row w g (arrow (existsCode a) (existsCode b)) 1 result

def existential (h : Proof Δ (invariant (.unary .succ w) (exCtx g a) a b p)) :
    Proof Δ (invariant w g (existsCode a) (existsCode b) (exCode w g a b p)) := by
  have ha := h.conjLeft
  have hb := h.conjRight.conjLeft
  refine .conjIntro (exOk ha) (.conjIntro (exOk hb) (.impIntro ?_))
  let H := envOk w g
  have ctx : Proof (H :: Δ) H := .logical (.premise .zero)
  have oa := PRA.under H ha
  have ob := PRA.under H hb
  let G := fromEnv (extendEnv (exOk oa) ctx)
  have k := Template.shifted G
  have m := extendEnv oa k
  have body := applyRow m ob ((PRA.under H h.conjRight.conjRight).impElim m) (premise k oa)
  exact introArithmetic ctx (exOk oa) (exOk ob)
    (Template.mapExists G oa ob ⟨_,premise ctx (exOk oa)⟩ ⟨_,body⟩).check

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path