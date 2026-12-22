import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineStack
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open ClaimCode.Path.ArithmeticRead (direct directValid)
open TreeScan.Travel.Agreement
open Script.Scan (nonzeroTerm liveEq)
open Template (Row pairMove)
open Transfer Aux Aux.Replay
open Safe
open ScannerCode (fixedP)
open RootCut (four)
set_option maxRecDepth 9000
set_option maxHeartbeats 90000
set_option pp.maxSteps 120
namespace CodeValidity
open Indexed (X W fetch scan)
open SourceProgram (tagged paired literal)
open SourceProgram.Checked (ok tagOk pairOk literalOk)
open Translation (lhsLt rhsLt fromLeft fromRight fromTail)
open Scan.MP (lhs)
variable {n : Nat} {Δ : List (Formula n)} {x y a b i d : Term n}
variable {p q s : Program 2}

open OpenCode (Part)
open TupleCode (first rest stack run)
open Sequence (headEq restEq)
open TreeScan.Travel.Inputs.Test (termEq)
variable (part : Part) {m : Nat} {t : Term n}

open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)

def law (x d t i : Term n) :=
  Formula.imp (ok t) (.imp (Internal.lower d i) (returning part x d t i))

theorem lawSub (σ : Fin n → Term m) :
    (law part x d t i).subst σ = law part (x.subst σ) (d.subst σ) (t.subst σ) (i.subst σ) := by
  simp only [law,ok,symbolOk,Internal.lower,returning,reverse,state,first,rest,stack,cons,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_one,numberSubst]

def beginAt (x d t : Term n) : Proof Δ (law part x d t .zero) := by
  let Γ := Internal.lower d .zero :: ok t :: Δ
  have e := Sequence.base (Δ := Γ) Part.back (cons t (stack (state part x d)))
  have l := mapOne headP (mapOne headP (mapOne headP
    (mapTwo (run part.down) (subZero (Δ := Γ) d).symmEq (.refl x))))
  exact .impIntro (.impIntro (.conjIntro ((restEq e).eqTrans l)
    (SeedSymbols.move (headEq e) (.logical (.premise (.succ .zero))))))

def stepAt (h : Proof Δ (law part x d t i)) : Proof Δ (law part x d t (.unary .succ i)) := by
  let H := Internal.lower d (.unary .succ i)
  let Γ := H :: ok t :: Δ
  have lt : Proof Γ H := assumeEq
  have a := ((PRA.under H (PRA.under (ok t) h)).impElim (.logical (.premise (.succ .zero)))).impElim
    (withinPrev lt)
  exact .impIntro (.impIntro (advance part a lt))

def runAt (x d t i : Term n) : Proof Δ (law part x d t i) := by
  let A := law part (rise x) (rise d) (rise t) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp (.eq _ _) (.conj (.eq _ _) (.eq _ _)))) ?_ ?_
    · simp only [A,Formula.instantiate,lawSub,dropRise,Term.subst,Fin.cases_zero]
      exact beginAt part _ _ _
    · simp only [A,atSuccessor,lawSub,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (stepAt part (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,lawSub,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

variable {Γ : List (Formula 2)} {u : Term 2}
def resume (i b g : Term 2) (h : Proof Γ (ok u)) : Proof Γ (ok (part.resume i b g u)) :=
  (((runAt part (cons i (cons b (cons g .zero))) i u i).impElim h).impElim (withinSelf _)).conjRight

open OpenCode (base rowsTerm payloadTerm start numbersCtx objectsCtx rowsCtx middle obj neg)
def assemble (h : Proof Γ (ok u)) : Proof Γ (ok (OpenCode.assemble u)) :=
  resume .number (.var 0) OpenCode.base start
    (resume .object width rowsTerm numbersCtx
      (resume .row (.var 0) payloadTerm objectsCtx
        (unpackOk OpenCode.least OpenCode.rest rowsCtx (unpackOk obj neg middle h))))

theorem agrees (h : Reads u) : Reads (guardedBinary u) :=
  fun m A ok data hl ho hn => binaryEval _ (h m A ok data hl ho hn)

def assembled (u : Term 2) : Proof Γ (ok (OpenCode.assemble (guardedBinary u))) :=
  assemble (checkedBinary u)

end CodeValidity
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
