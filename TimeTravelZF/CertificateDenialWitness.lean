import TimeTravelZF.CertificateInertFields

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

namespace Machine
open TreeScan.Travel (pair)
open Atomic (hd tl lhsAt rhsAt tag)
open Script.Scan (scopeValue)
open Bounds (inForm)
variable {r s k : Term n}

open ArityProgram (formulaArity)
open Script.Scan (needLive)


namespace Denied
open Template (HistoryRow)
variable {L : HistoryInduction.Language}


def contrapose (ctx : Proof Δ (envOk w g)) (ha : Proof Δ (well w a)) (hb : Proof Δ (well w b))
    (make : ∀ {u : Term n}, Proof Δ (envOk w u) → Row Δ w u a → Row Δ w u b)
    (h : Row Δ w g (Assembly.neg b)) : Row Δ w g (Assembly.neg a) := by
  have c := extendEnv (negOk hb) ctx
  have v := extendEnv ha c
  let result := make v ⟨_,premise c ha⟩
  have no := underPrefix (g := g) [a] v (negOk hb)
  have contra := applyRow v (bottomOk _) no result.check
  have minor := introArithmetic c ha (bottomOk _) contra
  have major := introArithmetic ctx (negOk hb) (negOk ha) minor
  exact ⟨_,applyRow ctx (negOk ha) major h.check⟩

def eliminateDouble (ctx : Proof Δ (envOk w g)) (ha : Proof Δ (well w a))
    (h : Row Δ w g (Assembly.neg (Assembly.neg a))) : Row Δ w g a := by
  have c := extendEnv (negOk (negOk ha)) ctx
  have v := extendEnv (negOk ha) c
  have bad := applyRow v (bottomOk _)
    (underPrefix (g := g) [Assembly.neg a] v (negOk (negOk ha))) (premise c (negOk ha))
  have k := introArithmetic c (negOk ha) ha (explode v ha bad)
  have r := applyRow c ha (Template.classicalRow c ha (bottomOk _)).check k
  exact ⟨_,applyRow ctx ha (introArithmetic ctx (negOk (negOk ha)) ha r) h.check⟩

def affirm (ctx : Proof Δ (envOk w g)) (hy : Proof Δ (expression w y))
    (ok : Proof Δ (inForm i (cons .one a)))
    (h : Row Δ w g (Assembly.neg (truth (cons .one a) y))) :
    Row Δ w g (truth a y) :=
  eliminateDouble ctx (truthValid hy) (h.cast (pairMove 3 (truthNeg y ok) (.refl bottom)))

def introduce (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x))
    (hy : Proof Δ (expression w y)) (ok : Proof Δ (inForm i (cons (.numeral 3) a)))
    (h : Row Δ w g (truth a (packed x y))) :
    Row Δ w g (truth (cons (.numeral 3) a) y) := by
  have child := Bounds.childBound ok
  let bodyRow := reopen ctx hx hy child h
  exact Row.cast ⟨_,packRow ctx (bodyValid hy child) hx bodyRow.check⟩ (readExists y ok).symmEq

def atWitness (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x))
    (hy : Proof Δ (expression w y)) (ok : Proof Δ (inForm i (cons (.numeral 3) a)))
    (h : Row Δ w g (Assembly.neg (truth (cons (.numeral 3) a) y))) :
    Row Δ w g (Assembly.neg (truth a (packed x y))) :=
  contrapose ctx (truthValid (appTwo .pairCode hx hy)) (truthValid hy)
    (fun env r => introduce env hx hy ok r) h

end Denied

end Machine

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path