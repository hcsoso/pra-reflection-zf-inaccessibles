import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainScalarLink
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineLeftFire
import TimeTravelZF.CertificateSessionMinimumSeedNumberSavedRead
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Coding Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 450000


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Template (Row)
open TreeScan Lowering
open Script.Scan (nonzeroTerm liveEq)
open ScannerCode (fixedP)
open Safe (args3 hit apply3)
open Slot (compiled peak)
open ScanTable
namespace Numerics
namespace Eval
variable {S : Slot 2} {p q : Program 3} {x y z a g b u v : Term n}
variable {Γ : List (Formula 2)} {W G X Y Z A B C U V : Term 2}
set_option pp.maxSteps 120

open ScanTable.LaunchCode.ForEngine.Outer.Evaluation (Ready)
open ScanTable.LaunchCode.ForEngine.Outer.Evaluation (applyZero)
open SourceProgram.Checked (run runOk)
open RootCut (four)
open Safe (probe probeOk)
open Links (added denied cutRead)
open Carry (read wide number)

open Dynamic.Session.PhysicalLaunch.NumberSite
open TreeScan.Travel.Agreement
open TreeScan.Travel.Inputs
open Transfer
open Script.Scan (tl hd)
open TreeScan.Travel (mem memTail memHead)
open Links (minus has)
open Fabric.Agree.Rule (applyAt)
open DynamicSite (Bound wide safe)
open DynamicSite.Callback (production localSlot localGood boundAt)
variable {s t : DynamicSite} {i j k : Nat} {d : Term n}
variable {D N I F : Term 2}



variable {w c e f τ l : Term n}

open PathFold.Packed
open Quote (Link)
variable {T : Slot n}

open ClaimCode.Path (raised raiseApp raiseRef vectorCons vectorNil appMove)
open NumberSaved.Action (bin uni raiseBin)
open SeedDenotation (tag arithmetic pair)
open SourceProgram.Checked.AllowanceRead (target)
open Fabric.Agree
open Translation (split)
variable {o j₀ k₀ : Term n}
attribute [local irreducible] Arithmetic.Certificate.program

open Template (pairMove)
open SourceProgram.Checked (AllowanceRead.call)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
variable {m₀ : Nat} {t r₀ : Term 1} {ρ : Fin 1 → Term n}

variable {M : Nat}
open NumberSaved.Action (diag)
open SeedDenotation (boundVar localEq freeEq)

def translated (r d j : Term n) := ClaimCode.Path.raised r (SeedDenotation.arithmetic j d)

def boundEq (r : Term n) (lt : Proof Δ (.eq (.binary .sub d j₀) (.unary .succ a))) :
    Proof Δ (.eq (translated r d (cons .zero j₀)) (boundVar j₀)) :=
  (mapTwo Substitution.raise (.refl r) (localEq _ _ lt)).eqTrans (bound r _)

def bareValue (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x))
    (lt : 4 < M) (j : Term n) :
    Link Δ w g (applyAt ((Paired.port M (Paired.constant n) j).code
      (Fabric.scalar (Paired.value M))) x) (boundVar j) := by
  let S := Paired.port M (Paired.constant n) j
  have ok : S.Good Δ := fun _ => fixedSymbol (.zero 3)
  let p := scalar (T := S) (Nat.lt_trans (by decide) lt) (fun _ => rfl) ok ctx hx (Paired.value M)
  let q := outTag ctx (T := S) (ρ := fun _ : Fin 1 => x) (t := Paired.markerAt M (.var 0)) lt 0
    (literalAt ctx hx M j)
  let h := Quote.tag ctx 0 (Quote.same ctx (numeralOk w j))
  let e := Quote.Embed.tagAt ctx 0 (Quote.Embed.literalAt ctx j)
  exact Quote.chain ctx (Quote.chain ctx p q) (Quote.chain ctx h (Quote.Embed.sym ctx e.link))

def freeShift (r : Term n) (ge : Proof Δ (.eq (.binary .sub d j₀) .zero)) :
    Proof Δ (.eq (translated r d (cons .zero j₀)) (uni Literal.program
      (cons .zero (.unary .succ (.binary .add r (.binary .sub j₀ d)))))) := by
  refine (mapTwo Substitution.raise (.refl r) (freeEq _ _ ge)).eqTrans
    ((raiseUni r Literal.program _).eqTrans (uniMove _ ((raiseRef r _).eqTrans ?_)))
  exact mapTwo .nodeCode (.refl _) ((succAdd _ _).eqTrans (mapOne .succ (addComm _ _)))

def equalShift (r d : Term n) :
    Proof Δ (.eq (translated r d (cons .zero d)) (uni Literal.program (cons .zero (.unary .succ r)))) :=
  (freeShift r (diag d)).eqTrans (uniMove _ (mapTwo .nodeCode (.refl _)
    (mapOne .succ ((mapTwo .add (.refl _) (diag d)).eqTrans (addZero r)))))

def hitValue (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x))
    (lt : 4 < M) (lim : Slot.termPeak Rule.readOne < M)
    (read : Link Δ w g (Pattern.expr (fun _ : Fin 1 => x) Rule.readOne)
      (cons .zero (.unary .succ l))) (d : Term n) :
    Link Δ w g (applyAt ((Paired.port M (Paired.constant n) d).code
      (Fabric.scalar (Literal.numeral Rule.readOne))) x) (translated l d (cons .zero d)) := by
  let S := Paired.port M (Paired.constant n) d
  have ok : S.Good Δ := fun _ => fixedSymbol (.zero 3)
  let p := scalar (T := S) (Nat.lt_trans (by decide) lt) (fun _ => rfl) ok ctx hx (Literal.numeral Rule.readOne)
  let q := Quote.cast read (S.staticTerm _ _ lim) (.refl _)
  exact Quote.cast (Quote.chain ctx p (outLiteral ctx lt q)) (.refl _) (equalShift _ _).symmEq
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
