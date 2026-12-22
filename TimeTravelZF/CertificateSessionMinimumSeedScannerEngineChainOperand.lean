import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainChannels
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

open NumberSaved.Action (Reads retarget change project projectLink finishRead)

open Fabric.Step (data pack)
open Fabric.Step.Fold (same)
variable {P Q R : Triple n} {gt : 3 < M} {lt : 4 < M}
namespace Channels

open Dynamic.Session.PhysicalLaunch.Switch.Six (subCode)
open Fabric.Step.AuxFold renaming args → leafArgs
open Fabric.Step.Fold (unpack)
open Bounds (inTerm)
variable {z₀ : Term n}

def arg (u l : Term n) := Fabric.Step.AuxFold.input .zero .zero (Travel.pair u l)

def inputEq (u l : Term n) :
    Proof Δ (.eq (Fabric.Step.AuxFold.params (arg u l)) (Travel.pair u l)) :=
  pairFields.right _ _

def terms (lt : 4 < M) (μ d a : Term n) := (Paired.terms lt).atTerm μ d a

theorem termsEq (lt : 4 < M) (μ d a : Term n) :
    terms lt μ d a =
      let p := Paired.result lt μ d a
      ⟨RootCode.guardThree (fst p),RootCode.guardThree (snd p),RootCode.guardThree (fst p)⟩ := by
  simp only [terms,Paired.terms,Fabric.Step.AuxFold.Terms.atTerm,RootCode.guardThree,
    RootCode.guardTerm,Paired.result,runSub,fst,snd,Term.subst_unary,Term.subst_binary,
    Term.subst_ternary,Pattern.substNum]
  rfl

theorem subTerms (σ : Fin n → Term m) :
    ((Paired.terms lt).atTerm μ d a).head.subst σ = (terms lt (μ.subst σ) (d.subst σ) (a.subst σ)).head := by
  change (terms lt μ d a).head.subst σ = _
  simp only [termsEq,RootCode.guardThree,RootCode.guardTerm,Paired.result,runSub,fst,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,Pattern.substNum]

theorem subBody (σ : Fin n → Term m) :
    ((Paired.terms lt).atTerm μ d a).body.subst σ = (terms lt (μ.subst σ) (d.subst σ) (a.subst σ)).body := by
  change (terms lt μ d a).body.subst σ = _
  simp only [termsEq,RootCode.guardThree,RootCode.guardTerm,Paired.result,runSub,snd,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,Pattern.substNum]

def atTerm (lt : 4 < M) (lim : Slot.termPeak Rule.readOne < M)
    (h : Frame Δ w g x u e l) (ok : Proof Δ (inTerm (Descent.room (.binary .sub u l) d) a))
    (ha : Proof Δ (.eq b a)) :
    Draw Δ w g x (terms lt (Fabric.Step.AuxFold.params (arg u l)) d b)
      (translated (.unary .succ l) (.unary .succ d) a) (translated l d a) := by
  let μ := Fabric.Step.AuxFold.params (arg u l)
  have v := Terms.readAt lt lim h ok (inputEq u l) ha
  have r : Draw Δ w g x (Paired.data (Paired.result lt μ d b))
      (translated (.unary .succ l) (.unary .succ d) a) (translated l d a) :=
    ⟨v.valid,v.head,v.body⟩
  rw [termsEq]
  exact r.cast (.conjIntro (RootCode.yes _ _ v.valid.head)
    (.conjIntro (RootCode.yes _ _ v.valid.body) (RootCode.yes _ _ v.valid.head))) (.refl _) (.refl _)

def relation (gt : 3 < M) (P Q : Triple n) : Triple n :=
  let a := Leaf.combine gt P.head Q.head
  ⟨a,Leaf.combine gt P.body Q.body,a⟩

def paired (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x)) (lt : 4 < M)
    (h : Draw Δ w g x P a b) (r : Draw Δ w g x Q c f) (gt : 3 < M) :
    Draw Δ w g x (relation gt P Q) (pair a c) (pair b f) := by
  have v := Leaf.combineOk gt h.valid.head r.valid.head
  exact ⟨⟨v,Leaf.combineOk gt h.valid.body r.valid.body,v⟩,
    Fixed.combine ctx hx lt h.valid.head r.valid.head h.head r.head,
    Fixed.combine ctx hx lt h.valid.body r.valid.body h.body r.body⟩

def entry (P : Triple n) (y : Term n) : Triple n := ⟨P.head,P.body,emit (target y)⟩
def entered (h : Draw Δ w g x P a b) (y : Term n) : Draw Δ w g x (entry P y) a b :=
  ⟨⟨h.valid.head,h.valid.body,RootCode.guardThreeOk _⟩,h.head,h.body⟩

def supplied (lt : 4 < M) (gt : 3 < M) (j : Fin 8) (m d x : Term n) :=
  (((Paired.terms lt).leaves gt).term j).subst (leafArgs m d x)

theorem supplied5 (lt : 4 < M) (gt : 3 < M) (m d x : Term n) :
    supplied lt gt 5 m d x = pack (entry (terms lt (Fabric.Step.AuxFold.params m) d (fst x)) (snd x)) .zero := by
  change (((Paired.terms lt).entry (.var (n := 3) 0) (.var 1) (.var 2)).subst (leafArgs m d x)) = _
  simp only [Fabric.Step.AuxFold.Terms.entry,Fabric.Step.AuxFold.Terms.index,Fabric.Step.pack,Travel.pair,
    subTerms,subBody,RootCode.guardThree,RootCode.guardTerm,Leaf.emit,Pattern.substCons,
    Pattern.substNum,fst,snd,Term.subst_one,Term.subst_zero,Term.subst_unary,Term.subst_binary,Term.subst_ternary]
  rfl

theorem suppliedPair (lt : 4 < M) (gt : 3 < M) (m d x : Term n) :
    (((Paired.terms lt).relation gt (.var (n := 3) 0) (.var 1) (.var 2)).subst (leafArgs m d x)) =
      pack (relation gt (terms lt (Fabric.Step.AuxFold.params m) d (fst x))
        (terms lt (Fabric.Step.AuxFold.params m) d (snd x))) .zero := by
  simp only [Fabric.Step.AuxFold.Terms.relation,Fabric.Step.pack,Travel.pair,Leaf.combine,
    subCode,subTerms,subBody,fst,snd,Term.subst_zero,Term.subst_unary,Term.subst_binary]
  rfl
end Channels
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
