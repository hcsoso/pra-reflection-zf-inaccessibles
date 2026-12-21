import TimeTravelZF.CertificateDenialChallenge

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


open ClaimCode.Matching (linksAt numbers)
namespace Challenge
variable {f : Term n}

def context (g f y i a : Term n) :=
  cons (Assembly.neg (truth a y)) (cons (linksAt (numbers f) y i) g)

def branch (ctx : Proof Δ (envOk w g)) (hf : Proof Δ (expression w f))
    (hy : Proof Δ (expression w y)) (ok : Proof Δ (inForm i a)) :
    Challenge Δ w (context g f y i a) f y i a := by
  have links := Matching.linksOk i (Matching.ready hf hy)
  have no := negOk (truthValid (a := a) hy)
  have c := extendEnv links ctx
  have v := extendEnv no c
  exact ⟨v,hf,hy,ok,⟨_,underPrefix (g := g) [Assembly.neg (truth a y)] v links⟩,
    ⟨_,premise c no⟩⟩

def left (h : Challenge Δ w g f y i (split (.numeral 2) a b)) :
    Challenge Δ w (context g f y i a) f y i a :=
  branch h.ctx h.frame h.tuple (Bounds.splitAt (Bounds.andArity a b) h.scope).conjLeft

def right (h : Challenge Δ w g f y i (split (.numeral 2) a b)) :
    Challenge Δ w (context g f y i b) f y i b :=
  branch h.ctx h.frame h.tuple (Bounds.splitAt (Bounds.andArity a b) h.scope).conjRight

def recover (h : Challenge Δ w g f y i a)
    (r : HistoryRow L Δ w (context g f y i b) bottom) : HistoryRow L Δ w g (truth b y) := by
  have c := extendEnv (Matching.linksOk i (Matching.ready h.frame h.tuple)) h.ctx
  let p := HistoryRow.byContradiction c (truthValid (a := b) h.tuple) r
  exact p.discharge.apply (h.matching.history L)

def combine (h : Challenge Δ w g f y i (split (.numeral 2) a b))
    (l : HistoryRow L Δ w (context g f y i a) bottom)
    (r : HistoryRow L Δ w (context g f y i b) bottom) : HistoryRow L Δ w g bottom := by
  let denial := h.denied.cast (pairMove 3 (truthAnd y h.scope) (.refl bottom))
  let pair := pairLaw h.ctx (truthValid (a := a) h.tuple) (truthValid (a := b) h.tuple)
  exact (denial.history L).apply (((pair.history L).apply (h.recover l)).apply (h.recover r))

end Challenge

end Denied

end Machine

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path