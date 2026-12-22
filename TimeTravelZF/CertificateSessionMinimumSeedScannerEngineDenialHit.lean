import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineDenialResult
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
namespace Links
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open TreeScan Lowering

open PathFold.Packed
open PRA.Specialize
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n m : Nat} {Δ : List (Formula n)} {w g a b c i d t p x y j : Term n}

open Carry (read wide number moveWide moveRead subRead subWide general exprPair wideEq)
open TreeScan.Travel.Inputs
open RootCut (four)
open Literal (terminalCheck)
variable {u l r : Term n}

open Quote (Link call)
open TupleCode (first rest)
open Sequence (state)
namespace Inherit
variable {s : Term n}

def inEntry (k : Nat) (ctx : Proof hypotheses (envOk width G)) :
    Row hypotheses width G (has DenialCode.code (TupleCode.entry k)) := by
  let v := four RootCut.target DenialCode.code RootCut.target DenialCode.code
  have ok : ∀ i, Proof hypotheses (expression width (v i)) :=
    Fin.cases targetOk (Fin.cases denialOk (Fin.cases targetOk (Fin.cases denialOk (fun j => Fin.elim0 j))))
  let x := TupleCode.front k (.var (n := 4) 0) (.var 1)
  have h : Proof [] (present x (.var 1)) := presentTail _ (presentHead _ _)
  exact (congrArg (Row hypotheses width G) (hasEq v (.var 1) x)).mpr
    (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv ctx) h)

def inContext (env : Proof Δ (envOk w g)) (hi : Proof Δ (expression w i))
    (hb : Proof Δ (expression w b)) (hc : Proof Δ (expression w c))
    (ha : Proof Δ (expression w a)) (h : Row Δ w g (has a c)) :
    Row Δ w g (has (lift a) (Pattern.expr (four i b c c)
      (Tuple.context (rendered (.var 0)) (rendered (.var 1)) (.var 2)))) := by
  let v := four i b c a
  have ok : ∀ j, Proof Δ (expression w (v j)) :=
    Fin.cases hi (Fin.cases hb (Fin.cases hc (Fin.cases ha (fun j => Fin.elim0 j))))
  let t := Tuple.context (rendered (.var (n := 4) 0)) (rendered (.var 1)) (.var 2)
  let y := Term.unary Commute.targetLift (.var (n := 4) 3)
  have law : Proof [] (.imp (present (.var 2) (.var 3)) (present t y)) :=
    .impIntro (presentTail _ (presentTail _ (presentTail _ (mapMember _ (.logical (.premise .zero))))))
  let q := via env ok (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv env) law)
    ((congrArg (Row Δ w g) (hasEq v (.var 3) (.var 2))).mp h)
  have e : Pattern.expr (four i b c c) t = Pattern.expr v t := by
    let σ := four (.var (n := 4) 0) (.var 1) (.var 2) (.var 2)
    have k : t.subst σ = t := by
      simp only [t,Tuple.context,rendered,push,joinCode,tagTerm,imageOf,Pattern.substNum,
        Term.subst_binary,Term.subst_unary]
      rfl
    exact (onFour v (.var 0) (.var 1) (.var 2) (.var 2) t).trans (congrArg (Pattern.expr v) k)
  change Row Δ w g (has (lift a) (Pattern.expr (four i b c c) t))
  rw [e]
  exact (congrArg (Row Δ w g) (hasEq v y t)).mpr q

def denialHit (k : Nat) (ctx : Proof hypotheses (envOk width G)) :
    Row hypotheses width G (has DenialCode.code (GroupCode.log k)) := by
  let eq := NumericOnly.stableRow ctx
  let r := inContext ctx (Matrix.omegaOk width) Matrix.argsOk (Sequence.entryOk k) denialOk (inEntry k ctx)
  let m := Quote.Embed.Least.changeHas ctx (Sequence.initialOk k) eq r
  exact firstToLast constant (a := DenialCode.code) (p := eq.row.code) ctx denialOk (Sequence.preparedAt k)
    eq.row.check m

end Inherit
end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
