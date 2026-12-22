import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineFamilyRun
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

variable (scan : Family)
def firstToLast (env : Proof Δ (envOk (.unary .succ d) g)) (ha : Proof Δ (expression (.unary .succ d) a))
    (ready : Proof Δ (Sequence.prepared d b c)) (ok : Proof Δ (permit scan (.unary .succ d) g a p))
    (r : Row Δ (.unary .succ d) g (has (scan.value a .zero) c)) :
    Row Δ (.unary .succ d) g (has (scan.value a d) (Carry.current d b c d)) := by
  have h : Proof Δ (start scan g a d b c .zero p) :=
    .conjIntro env (.conjIntro ha (.conjIntro ready (.conjIntro (withinOf (zeroAdd d)) ok)))
  have lt := TreeScan.replaceBound (Δ := Δ) (.refl d) (zeroAdd d).symmEq (withinSelf d)
  let s := finish scan h lt (r.cast (moveHas (.refl _) (Carry.atZero d b c).symmEq))
  exact s.cast (moveHas (.refl _) (Carry.moveCurrent (zeroAdd d)))

def leastFamily : Family where
  value _ i := Quote.Embed.Least.value i
  left _ _ x _ := x
  right _ _ x _ := x
  subValue σ := by
    simp only [Quote.Embed.Least.value,SourceProgram.Checked.AllowanceRead.target,rendered,
      Quote.Embed.Least.symbol,Term.subst_unary]
  subPermit _ := rfl
  valid _ _ := numeralOk _ _
  link ctx _ _ i := Quote.Embed.Least.liftLink ctx i

def constant : Family where
  value x _ := x
  left _ _ _ p := .unary (course Base.proofStep) p
  right w g x _ := seq w g (equals (lift x) x)
  subValue _ := rfl
  subPermit σ := by
    simp only [lift,Quote.call,Pattern.substExpr,seq,cons,equals,Formula.subst,Term.subst_binary,
      Term.subst_unary,Term.subst_one]
  valid h _ := h
  link ctx h e _ := ⟨Quote.callOk _ (fun _ => h),h,_,e⟩

def firstMember (env : Proof Δ (envOk w g))
    (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b))
    (hc : Proof Δ (expression w c)) :
    Row Δ w g (Carry.member a (Pattern.expr (four a b c c)
      (Tuple.context (rendered (.var 0)) (rendered (.var 1)) (.var 2)))) := by
  let v := four a b c c
  have ok : ∀ j, Proof Δ (expression w (v j)) :=
    Fin.cases ha (Fin.cases hb (Fin.cases hc (Fin.cases hc (fun j => Fin.elim0 j))))
  let x := Tuple.context (rendered (.var (n := 4) 0)) (rendered (.var 1)) (.var 2)
  have h : Proof [] (present x (rendered (.var 0))) := presentHead _ _
  exact (congrArg (Row Δ w g) (Carry.memberEq v (.var 0) x)).mpr
    (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv env) h)

def leastHit (k : Nat) (ctx : Proof hypotheses (envOk width G)) :
    Row hypotheses width G (has GroupCode.least (GroupCode.log k)) := by
  let omega := Matrix.omegaOk width
  let mem := firstMember ctx omega Matrix.argsOk (Sequence.entryOk k)
  let h := Quote.Embed.atMember ctx omega (Sequence.initialOk k) (Quote.Embed.Least.firstLink ctx) mem
  let r := firstToLast leastFamily (a := TupleCode.omega) (p := .zero) ctx omega
    (Sequence.preparedAt k) (.refl _) h
  exact Quote.Embed.Least.changeHas ctx (Sequence.contextOk k)
    (Quote.Embed.sym ctx (Quote.Embed.Least.endLink ctx (.var 0))) r

end Inherit
end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
