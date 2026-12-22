import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainObjectRead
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

namespace Contexts
open TupleCode (first rest stack)
open Chains (state before depth prepared advanceBody advanceSource advanceArg pass)
open Sequence (headEq restEq)
variable {o r : Bool} {ι : Term n}


open Links (subOp)
open Carry (subRead general)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open PRA.Specialize
variable {τ₁ : Term n}

theorem subNegative (σ : Fin n → Term m) :
    (objectNegative a c).subst σ = objectNegative (a.subst σ) (c.subst σ) := by
  rw [objectNegative,Rename.plain,Carry.slotsSub]
  rfl
theorem subOutput (σ : Fin n → Term m) :
    (ObjectRoom.Instantiate.output a c).subst σ = ObjectRoom.Instantiate.output (a.subst σ) (c.subst σ) := by
  rw [ObjectRoom.Instantiate.output,Pattern.substExpr]
  unfold ObjectRoom.Instantiate.output
  congr 1
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

def demandSeven (w g u a b c τ p q : Term n) :=
  Formula.conj (envOk w g) (.conj (symbolOk (.numeral 3) u)
    (.conj (expression w a) (.conj (expression w b) (.conj (expression w c) (.conj (expression w τ)
      (.conj (Assembly.checked p w g (objectNegative a τ)) (Assembly.checked q w g (equals (ObjectRoom.Instantiate.output a c) b))))))))

def applySeven {L R : Term 2} (h : Proof Γ (demandSeven W G U A B C X L R)) :
    Row Γ W G (Carry.read U (objectNode A B C X) (added B X)) := by
  let a := h.conjRight.conjRight
  let b := a.conjRight
  let c := b.conjRight
  let t := c.conjRight
  exact objectReader h.conjLeft h.conjRight.conjLeft a.conjLeft b.conjLeft c.conjLeft t.conjLeft
    ⟨_,t.conjRight.conjLeft⟩ ⟨_,t.conjRight.conjRight⟩

def passSeven (env : Proof Δ (envOk w g)) (sym : Proof Δ (symbolOk (.numeral 3) u))
    (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b))
    (hc : Proof Δ (expression w c)) (ht : Proof Δ (expression w τ))
    (l : Row Δ w g (objectNegative a τ)) (r : Row Δ w g (equals (ObjectRoom.Instantiate.output a c) b)) :
    Row Δ w g (Carry.read u (objectNode a b c τ) (added b τ)) := by
  let C := demandSeven w g u a b c τ l.code r.code
  have free : QuantifierFree C := .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _)
    (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))))))
  have h : Proof Δ C := .conjIntro env (.conjIntro sym (.conjIntro ha (.conjIntro hb
    (.conjIntro hc (.conjIntro ht (.conjIntro l.check r.check))))))
  refine general free _ _ _ ?_ h
  simp only [C,demandSeven,envOk,symbolOk,expression,Assembly.checked,seq,cons,objectNode,subNegative,subOutput,equals,added,
    subRead,subOp,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,numberSubst]
  exact applySeven (.logical (.premise .zero))

def demandCut (w g u a b c τ p q : Term n) :=
  Formula.conj (envOk w g) (.conj (symbolOk (.numeral 3) u)
    (.conj (expression w a) (.conj (expression w b) (.conj (expression w c) (.conj (expression w τ)
      (.conj (Assembly.checked p w g (Carry.read u c (added a b))) (Assembly.checked q w g (Carry.read u τ (Links.denied a b)))))))))

def applyCut {L R : Term 2} (h : Proof Γ (demandCut W G U A B C X L R)) :
    Row Γ W G (Carry.read U (GroupCode.operation cutCell A B C X) B) := by
  let a := h.conjRight.conjRight
  let b := a.conjRight
  let c := b.conjRight
  let t := c.conjRight
  exact Links.cutRead h.conjLeft h.conjRight.conjLeft a.conjLeft b.conjLeft c.conjLeft t.conjLeft
    ⟨_,t.conjRight.conjLeft⟩ ⟨_,t.conjRight.conjRight⟩

def passCut (env : Proof Δ (envOk w g)) (sym : Proof Δ (symbolOk (.numeral 3) u))
    (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b))
    (hc : Proof Δ (expression w c)) (ht : Proof Δ (expression w τ))
    (l : Row Δ w g (Carry.read u c (added a b))) (r : Row Δ w g (Carry.read u τ (Links.denied a b))) :
    Row Δ w g (Carry.read u (GroupCode.operation cutCell a b c τ) b) := by
  let C := demandCut w g u a b c τ l.code r.code
  have free : QuantifierFree C := .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _)
    (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))))))
  have h : Proof Δ C := .conjIntro env (.conjIntro sym (.conjIntro ha (.conjIntro hb
    (.conjIntro hc (.conjIntro ht (.conjIntro l.check r.check))))))
  refine general free _ _ _ ?_ h
  simp only [C,demandCut,envOk,symbolOk,expression,Assembly.checked,seq,cons,Links.denied,added,
    subRead,subOp,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,numberSubst]
  exact applyCut (.logical (.premise .zero))


def sevenAt (env : Proof Δ (envOk (.unary .succ d) g)) (sym : Proof Δ (symbolOk (.numeral 3) u))
    (ready : Proof Δ (Chains.prepared d b c))
    (base : Row Δ (.unary .succ d) g (position true true d b c .zero))
    (lt : Proof Δ (Internal.lower (.unary .succ d) (.unary .succ ι))) :
    let x := state true d b c ι
    Row Δ (.unary .succ d) g (Carry.read u (Chains.leaf true x) (added (ObjectCode.rhs x) (TupleCode.ctx x))) := by
  intro x
  let h := ((Chains.pass true _ _ _ ι).impElim ready).impElim (withinPrev lt)
  let q := objectAt h lt (positionAt env ready base (withinPrev lt))
  let ok := Arity.move h.conjRight.conjLeft ready.conjLeft
  let i := ObjectRoom.Instantiate.Plan.atState env ok (Chains.remaining h lt)
  exact passSeven env sym (advanceSource ready h lt) (advanceBody ready h lt) (advanceArg h lt)
    h.conjRight.conjRight q i

end Contexts
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
