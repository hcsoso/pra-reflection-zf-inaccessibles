import TimeTravelZF.CertificateMixedCertificate

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation (lhsLt rhsLt)
open Descent (Spec room)
open Script.Scan (passLive needZero)
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Bounds (inForm inAtom inTerm)
variable {i m d : Term n}


open Inaccessible.Induction
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open TupleSyntax (positive transfer unmask mask bothAt zeroMask)
set_option maxHeartbeats 1800000


namespace MixedRead
open Template (Row Ambient pairMove)
open Walk (Action)
open AnswerCode.Route.Service (numeralStep)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p t : Term n}

open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (directValid)
open ClaimCode.Matching (headArgs)

open TreeScan (tagTerm joinCode replaceBound extendBound incBound capMax maxBounds)
open TreeScan.Travel.Denials (rank negRank pairRank binderRank)
open TreeScan.Travel.Inputs.Archive.Links (Signature.atom)
open NumeralOrder (bound boundOk liftBound leftMove)
open AllowanceRead (target)
open AnswerCode.Route.Enumeration (costOf costAtom costNeg costBind costPair)
open ClaimCode.Operand (fourOk sixOk)

namespace Build
open TreeScan.Travel (fst snd pair)
open ClaimCode.Path.ArithmeticRead.Traverse (call callEq five)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied (arity exactWidth)
open ClaimCode.Path.ArithmeticRead.Logic (Atomic.parts Atomic.tagLimit)
open Script.Scan (scopeValue)
open Descent (bump bumpZero bumpNext normalize give take)
open Target (choose)
variable {e s q : Term n}


open ObjectWalk
open ClaimCode.Path.ArithmeticRead (direct)

open TreeScan.Travel.Inputs.Archive TreeScan.Travel.Inputs.Archive.Links
open TreeScan.Travel (mapped)
open CleanRead.Build (width context board leftEnv rightEnv ready args)
variable {f g : Term n}

def relation : Formula 5 := atPair (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
def universal : Formula 5 := checkAt (.var 1) (.var 2) (.var 3) (.var 4)

def specializeLaw : Proof [] (.imp universal relation) :=
  .impIntro (.impIntro (applyAt (v := .var 1) (s := .var 2) (x := .var 3) (y := .var 4)
    (q := .var 0) (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

def inputs (q v s x y : Term n) : Fin 5 → Term n :=
  Fin.cases q (Fin.cases v (Fin.cases s (Fin.cases x (Fin.cases y Fin.elim0))))

theorem universalAt (q a s x y : Term n) :
    Pattern.form (direct (inputs q (value a) s x y)) universal = visible a s x y := by
  rfl

def specialize (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (inForm i a))
    (hq : Proof Δ (expression w q)) (hs : Proof Δ (expression w s))
    (hx : Proof Δ (expression w x)) (hy : Proof Δ (expression w y)) :
    Row Δ w g (Pattern.form (direct (inputs q (value a) s x y)) relation) := by
  have good : ∀ j, Proof Δ (expression w (inputs q (value a) s x y j)) :=
    fun j => Fin.cases hq (Fin.cases (valueOk a _) (Fin.cases hs
      (Fin.cases hx (Fin.cases hy (fun l => Fin.elim0 l))))) j
  let v := directValid good
  let law := Template.Standard.applyFixed v (fromEnv ctx) specializeLaw
  let row := certificate ctx ok hs hx hy
  rw [← universalAt q] at row
  exact ⟨_,applyRow ctx (Pattern.formProof v.valid relation) law.check row.check⟩

end Build
end MixedRead
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked