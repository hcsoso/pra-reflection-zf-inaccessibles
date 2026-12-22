import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineOpening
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
set_option maxHeartbeats 55000
set_option pp.maxSteps 120
namespace Unary
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open TreeScan Lowering
open Script.Counter (block)

def exposureLaw (a b t g : Term 4) :
    Proof [] (.imp (.eq (rendered t) (rendered (block a b))) (.imp (present g (rendered t))
      (need (rendered a) (rendered b) g))) :=
  .impIntro (.impIntro (Literal.member (Proof.eqTrans (.logical (.premise (.succ .zero)))
    (Tuple.renderBlock _ _)) (.logical (.premise .zero))))

def applied := need (rendered (.var 0)) (rendered (.var 1)) (.var 2)
theorem needEq (v : Fin 4 → Term 2) :
    needAt v = Pattern.form (direct v) applied := by
  let l := Term.binary .contextMember (.var (n := 4) 2) (tagTerm 10 (joinCode 9 (.var 0) (.var 1)))
  change equals (Pattern.expr (converted v) l) (Pattern.expr (converted v) .one) = _
  rw [convert,convert,Term.subst_one]
  simp only [l,tagTerm,joinCode,Term.subst_binary,Pattern.substNum]
  rfl

def compareAt (v : Fin 4 → Term 2) :=
  Pattern.form (direct v) (.eq (rendered (.var 3)) (rendered (block (.var 0) (.var 1))))
def targetAt (v : Fin 4 → Term 2) :=
  Pattern.form (direct v) (present (.var 2) (rendered (.var 3)))

def transport {v : Fin 4 → Term 2} (ctx : Proof Γ (envOk W G))
    (ok : ∀ i, Proof Γ (expression W (v i)))
    (ex : Row Γ W G (compareAt v)) (pos : Row Γ W G (targetAt v)) :
    Row Γ W G (needAt v) := by
  rw [needEq]
  let h := directValid ok
  let p := exposureLaw (.var 0) (.var 1) (.var 3) (.var 2)
  let y := Template.Standard.applyFixed h (ClaimCode.Path.fromEnv ctx) p
  let z := Pattern.formProof h.valid applied
  let w := Pattern.formProof h.valid (present (.var 2) (rendered (.var 3)))
  exact ⟨_,applyRow ctx z (applyRow ctx (arrowOk w z) y.check ex.check) pos.check⟩

def dataAt (k : Nat) := four TupleCode.omega TupleCode.args (TupleCode.entry k) RootCut.target

theorem headEq (σ : Fin 4 → Term 2) (g : Term 4) (x y : Term 2) :
    let ρ := four x y (Pattern.expr σ (push (rendered (.var 0)) g)) (σ 0)
    targetAt ρ = Pattern.form (direct σ) (present (push (rendered (.var 0)) g) (rendered (.var 0))) := by
  let l := Term.binary .contextMember (.var (n := 4) 2) (rendered (.var 3))
  let ρ := four x y (Pattern.expr σ (push (rendered (.var 0)) g)) (σ 0)
  have e : Pattern.expr ρ (rendered (.var 3)) = Pattern.expr σ (rendered (.var 0)) := by
    have fixed (f : Program 1) : Pattern.expr ρ (.unary f (.var 3)) = Pattern.expr σ (.unary f (.var 0)) := by
      simp only [Term.unary,Pattern.expr]
      congr 1
    exact fixed _
  have move (f : Program 2) (a b c d : Term 4) (p : Pattern.expr ρ a = Pattern.expr σ c)
      (q : Pattern.expr ρ b = Pattern.expr σ d) :
      Pattern.expr ρ (.binary f a b) = Pattern.expr σ (.binary f c d) := by
    simp only [Term.binary,Pattern.expr]
    congr 1
    apply congrArg
    funext i
    refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)) i
    · exact p
    · exact q
  change equals (Pattern.expr ρ l) (Pattern.expr ρ .one) = _
  rw [show Pattern.expr ρ l = Pattern.expr σ (.binary .contextMember (push (rendered (.var 0)) g)
    (rendered (.var 0))) from move _ _ _ _ _ rfl e]
  rfl

def targetMem (k : Nat) (ctx : Proof hypotheses (envOk width G)) :
    Row hypotheses width G (targetAt (dataAt k)) := by
  let σ := four RootCut.target DenialCode.code RootCut.target DenialCode.code
  let g := push (.var (n := 4) 1) (Denial.context k)
  have v := fourOk targetOk denialOk targetOk denialOk
  let law := presentHead (Δ := []) (rendered (.var (n := 4) 0)) g
  let p := Template.Standard.applyFixed (directValid v) (ClaimCode.Path.fromEnv ctx) law
  exact (congrArg (Row hypotheses width G) (headEq σ g TupleCode.omega TupleCode.args)).mpr p

def targetNeed (k : Nat) (ctx : Proof hypotheses (envOk width G))
    (ex : Row hypotheses width G (compareAt (dataAt k))) :
    Row hypotheses width G (needAt (dataAt k)) :=
  transport ctx (fourOk (Matrix.omegaOk width) Matrix.argsOk (Sequence.entryOk k) targetOk)
    ex (targetMem k ctx)

end Unary
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
