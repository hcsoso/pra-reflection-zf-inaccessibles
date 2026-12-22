import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainPositiveRows
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineDenialLaw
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

open TreeScan.Travel (fst snd)
open NumberSaved.Action (emit readBack total)
open ChainCode (translate)
variable {μ : Term n}

open Fabric (Triple firstOut secondOut second)
open DynamicSite (model)
variable {p₀ q₀ a₀ b₀ c₀ f₀ y₀ z₀ : Term n}

open Paired.Tape (selectZero selectSucc)
open Paired (variableAt port constant nearSite hitSite farSite savedProgram)

open SeedDescent.DepthFold (Check Contract Blueprint runSub)
open Paired.Tape (subApp)
open PathFold.Packed (Vector.Equal)
variable {r₁ r₂ : Term n} {v₀ v₁ : Fin 9 → Term n}

open SeedDescent.DepthFold.Contract (clause)

open Paired.Tape (renameVar renameBlank renameNext renameBoth)


namespace Positive
open TreeScan.Rename
open Arity.Instance (tr)
open ObjectRoom.Instantiate (liftOne liftPair tagMove)
open BodyInduction (holds)
open SourceProgram.Checked (runMove)
open PathFold.Packed
open Quote.Embed (quoted interpreted)
open Quote.Embed.Arg (fourLink atomLink)
open GroupCode (param)
variable {ι : Term n}

open Contexts (current advanceCtx)
open Chains (depth)
open Links (moveHas hasEq addedEq subHas)
open Sequence (headEq restEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open PRA.Specialize
variable {o : Bool}

def launch (env : Proof Δ (envOk w g)) (ha : Proof Δ (expression w a))
    (hc : Proof Δ (expression w c)) : Row Δ w g (has a (added a c)) := by
  let v := Scan.slots a c
  have ok : ∀ j, Proof Δ (expression w (v j)) := Fin.cases ha (Fin.cases hc (fun i => Fin.elim0 i))
  have e : has a (added a c) =
      Pattern.form (direct v) (present (push (.var 0) (.var 1)) (.var 0)) := by
    change has (Pattern.expr v (.var 0)) (added (Pattern.expr v (.var 0))
      (Pattern.expr v (.var 1))) = _
    rw [addedEq,hasEq]
  rw [e]
  exact Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv env) (presentHead _ _)

def recast (env : Proof Δ (envOk w g)) (hc : Proof Δ (expression w c))
    (h : Link Δ w g a b) (p : Row Δ w g (has a c)) :
    Row Δ w g (has b c) := by
  let v := Scan.slots a c
  let u := Scan.slots b c
  have ok : ∀ j, Proof Δ (expression w (v j)) := Fin.cases h.left (Fin.cases hc (fun i => Fin.elim0 i))
  let f := Term.binary .contextMember (.var (n := 2) 1) (.var 0)
  let l := Quote.Embed.Arg.rewriteTerm env u v
    (Fin.cases (Quote.Embed.sym env h) (Fin.cases (Quote.same env hc) (fun j => Fin.elim0 j))) f
  let q : Link Δ w g (Pattern.expr v f) (Pattern.expr v .one) :=
    ⟨l.right,Pattern.exprProof _ ok _,p⟩
  exact (Quote.chain env l q).row


def flow (o : Bool) : RowIteration 5 where
  claim v i p :=
    let w := Term.unary .succ (v 1)
    .conj (.eq (v 0) (depth o (v 1))) (.conj (envOk w (v 2)) (.conj (expression w (v 3))
      (.conj (Chains.prepared (v 1) (v 4) (v 5)) (Assembly.checked p w (v 2)
        (has (v 3) (current o (v 1) (v 4) (v 5) i))))))
  free _ _ _ := .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _)
    (.conj (.conj (.imp (.eq _ _) .falsum) (.eq _ _)) (.eq _ _))))
  sub := by
    intro n m v i p σ
    simp only [Contexts.Reverse.subDepth,envOk,expression,Chains.prepared,Arity.subValid,Assembly.checked,seq,cons,
      subHas,Contexts.current,Chains.state,TupleCode.ctx,TupleCode.first,TupleCode.rest,Sequence.push,Formula.subst,
      Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one]
  move := by
    intro n Γ v i a b e h
    let r := h.conjRight
    let l := r.conjRight
    exact .conjIntro h.conjLeft (.conjIntro r.conjLeft (.conjIntro l.conjLeft
      (.conjIntro l.conjRight.conjLeft ((mapOne (course Base.proofStep) e).eqTrans l.conjRight.conjRight))))

def pushStep (o : Bool) : (flow o).Step := by
  have h : Proof [(flow o).input] (flow o).input := .logical (.premise .zero)
  let a := h.conjRight
  let b := a.conjRight
  let c := b.conjRight
  let ready := c.conjRight.conjLeft
  let lt := TreeScan.replaceBound a.conjLeft (.refl _) h.conjLeft
  let p := ((Chains.pass o _ _ _ _).impElim ready).impElim (withinPrev lt)
  let l := Links.Sweep.extend b.conjLeft c.conjLeft (Chains.advanceBody ready p lt)
    p.conjRight.conjRight ⟨_,c.conjRight.conjRight⟩
  let z := l.cast (moveHas (.refl _) (advanceCtx o _ _ _ _).symmEq)
  exact ⟨_,.conjIntro a.conjLeft (.conjIntro b.conjLeft (.conjIntro c.conjLeft (.conjIntro ready z.check)))⟩

def carry (o : Bool) (env : Proof Δ (envOk (.unary .succ d) g))
    (ha : Proof Δ (expression (.unary .succ d) a)) (ready : Proof Δ (Chains.prepared d b c))
    (h : Row Δ (.unary .succ d) g (has a c)) :
    Row Δ (.unary .succ d) g (has a (current o d b c (depth o d))) := by
  let v : Fin 6 → Term n := Fin.cases (depth o d) (Fin.cases d (four g a b c))
  have e := Sequence.base (Δ := Δ) (Chains.down o) (Sequence.push (depth o d) b c)
  let p := h.cast (moveHas (.refl _) (headEq (restEq (restEq e))).symmEq)
  have l : Proof Δ ((flow o).claim v .zero p.code) :=
    .conjIntro (.refl _) (.conjIntro env (.conjIntro ha (.conjIntro ready p.check)))
  exact ⟨_,((flow o).finish (pushStep o) l).conjRight.conjRight.conjRight.conjRight⟩

def through (env : Proof hypotheses (envOk width G)) (k : Nat) :
    Row hypotheses width G (has (translate .zero ObjectCode.body .zero) (TupleCode.ctx (ObjectCode.saved k))) := by
  let h := body env
  let a := recast env (Groups.entryOk k) h (launch env h.left (Sequence.contextOk k))
  let r := Closed.bookRead env (show Proof hypotheses (Uniform.admissible (.var 0) (.var 1)) from
    .logical (.premise .zero))
  let z := Links.Sweep.extend env h.right r.left (Groups.entryOk k) a
  exact carry true env h.right (Chains.objectOK k) (carry false env h.right (Chains.startOK k) z)

end Positive
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
